module

meta import ConAgua.L.Semantics
meta import ConAgua.Arena.Store
public import ConAgua.Arena.LiftL
public import ConAgua.Arena.WhnfIota
import ConAgua.Census.Attr
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr

@[expose] public section

/-!
# The ι hypotheses' prefix fold: the L code and the program (con-leche task #670)

A recursor rule's body under its `rP` prefix and `nf` field binders mentions the recursor at its
own prefix in every induction hypothesis: `r.{us} #p₁ … #p_rP`, the last argument the bound
variable `k` (the cursor: `nf` at the root, one more under each binder). `fold_entry` replaces
each such node by one variable bound outside the prefix, `bvar (k + rP)`, so that the ι step
substitutes the redex's own prefix node there (`iota_rec_fire2`).

* `prefix_node_b(r, us, m, k, e)`: is `e` the prefix node `r.{us} #(k + m - 1) … #k`? A walk down
  the spine (the twin's `prefixNodeB`, structural on `m`), the head's name and levels compared by
  handle; a dangling handle on the way aborts (`expr_view_ok`, the twin's `view` fails there).
* `fold_go(h, k, r, us, rP, fu)` and its arms: `lift_go`'s shape (`LiftL.lean`) at cursor `k`:
  the derived-word cutoff, the view checks, the leaves answer `h` (a `bvar` too), the compound
  arms probe the memo `lf_find(h, k)` first; the `app` arm tests the node itself
  (`prefix_node_b`) before its children, a prefix node folding to `intern_bvar(k + rP)` (an
  `abort` where `k + rP` wraps: the twin's `addWord` fails there).
* `fold_entry(r, us, rP, h, k, f)`: the walk between two `lf_clear`s, the handle returned masked
  to 32 bits (as `inst_entry`).

The memo is `liftLooseBVars`' (`lfSch`, the twin's `liftC`): the two walks never nest, both
entries clear it around their walk, and the key and value have the same shape (con-ron's DESIGN
`### Task #214`).
-/

namespace L.Arena

/-! ## The L code -/

/-- con-ron: ConRon/Arena/ExprOps.lean:2102-2120 ConRon.Arena.prefixNodeB -/
@[no_expose, l_impl ConRon.Arena.prefixNodeB]
def prefixNodeBL : FunDecl := lfn (r, us, m, k, e) locals (t, i, a, ta, ia, u) {
  while m != 0 {
    if ⟦e⟧.tag != 4 { u := call expr_view_ok(e); return 0 };
    (t, i) := node APP⟦e⟧;
    a := APP⟨t, i⟩.a;
    if ⟦a⟧.tag != 0 { u := call expr_view_ok(a); return 0 };
    (ta, ia) := node BVAR⟦a⟧;
    if BVAR⟨ta, ia⟩.i != k { return 0 };
    if k + 1 == 0 { abort };
    k := k + 1;
    m := m - 1;
    e := APP⟨t, i⟩.f
  };
  if ⟦e⟧.tag != 3 { u := call expr_view_ok(e); return 0 };
  (t, i) := node CONST⟦e⟧;
  if CONST⟨t, i⟩.n != r { return 0 };
  return u64(CONST⟨t, i⟩.us == us)
}

/-- con-ron: ConRon/Arena/ExprOps.lean:2124-2151 ConRon.Arena.foldPrefixGo -/
@[no_expose, l_impl ConRon.Arena.foldPrefixGo]
def foldGo : FunDecl := lfn (h, k, r, us, rP, fu) locals (x, g, t, i, y) {
  if fu == 0 { abort };
  x := call der_bv(h);
  if x < 32767 && x <= k { return h };
  g := ⟦h⟧.tag;
  t := ⟦h⟧.tier;
  i := ⟦h⟧.idx;
  if t != 0 && CTL.u64[1] == 0 { abort };
  if g == 0 { if BVAR⟨t⟩.count <= i { abort }; return h };
  if g == 4 { i := ⟦h⟧.aidx; if APP⟨t⟩.count <= i { abort }; y := call fold_app(h, k, r, us, rP, fu - 1); return y };
  if g == 5 { if LAM⟨t⟩.count <= i { abort }; y := call fold_lam(h, k, r, us, rP, fu - 1); return y };
  if g == 6 { if FORALL⟨t⟩.count <= i { abort }; y := call fold_forall(h, k, r, us, rP, fu - 1); return y };
  if g == 7 { if LET⟨t⟩.count <= i { abort }; y := call fold_let(h, k, r, us, rP, fu - 1); return y };
  if g == 9 { if PROJ⟨t⟩.count <= i { abort }; y := call fold_proj(h, k, r, us, rP, fu - 1); return y };
  if g == 1 { if FVAR⟨t⟩.count <= i { abort }; return h };
  if g == 2 { if SORT⟨t⟩.count <= i { abort }; return h };
  if g == 3 { if CONST⟨t⟩.count <= i { abort }; return h };
  if g == 8 { if LIT⟨t⟩.count <= i { abort }; return h };
  abort
}

/-- con-ron: ConRon/Arena/ExprOps.lean:2153-2172 ConRon.Arena.foldArmApp -/
@[no_expose, l_impl ConRon.Arena.foldArmApp]
def foldApp : FunDecl := lfn (h, k, r, us, rP, fu) locals (fd, j, d, pb, t, i, f, a, x, y, z, u) {
  (fd, j, d) := call lf_find(h, k);
  if fd != 0 { return LMEMO.u64[j * 4 + 3] };
  pb := call prefix_node_b(r, us, rP, k, h);
  if pb != 0 {
    if k + rP < k { abort };
    z := call intern_bvar(k + rP);
    (fd, j, d) := call lf_find(h, k);
    u := call lf_put(h, k, z, fd, j);
    return z
  };
  t := ⟦h⟧.tier;
  i := ⟦h⟧.aidx;
  f := APP⟨t, i⟩.f;
  a := APP⟨t, i⟩.a;
  x := call fold_go(f, k, r, us, rP, fu);
  y := call fold_go(a, k, r, us, rP, fu);
  z := call mk_app(x, y);
  (fd, j, d) := call lf_find(h, k);
  u := call lf_put(h, k, z, fd, j);
  return z
}

/-- con-ron: ConRon/Arena/ExprOps.lean:2174-2186 ConRon.Arena.foldArmLam -/
@[no_expose, l_impl ConRon.Arena.foldArmLam]
def foldLam : FunDecl := lfn (h, k, r, us, rP, fu) locals (fd, j, d, t, i, f, a, x, y, z, u) {
  if k + 1 == 0 { abort };
  (fd, j, d) := call lf_find(h, k);
  if fd != 0 { return LMEMO.u64[j * 4 + 3] };
  t := ⟦h⟧.tier;
  i := ⟦h⟧.idx;
  f := LAM⟨t, i⟩.ty;
  a := LAM⟨t, i⟩.b;
  x := call fold_go(f, k, r, us, rP, fu);
  y := call fold_go(a, k + 1, r, us, rP, fu);
  z := call mk_lam(x, y);
  (fd, j, d) := call lf_find(h, k);
  u := call lf_put(h, k, z, fd, j);
  return z
}

/-- con-ron: ConRon/Arena/ExprOps.lean:2188-2200 ConRon.Arena.foldArmForallE -/
@[no_expose, l_impl ConRon.Arena.foldArmForallE]
def foldForall : FunDecl := lfn (h, k, r, us, rP, fu) locals (fd, j, d, t, i, f, a, x, y, z, u) {
  if k + 1 == 0 { abort };
  (fd, j, d) := call lf_find(h, k);
  if fd != 0 { return LMEMO.u64[j * 4 + 3] };
  t := ⟦h⟧.tier;
  i := ⟦h⟧.idx;
  f := FORALL⟨t, i⟩.ty;
  a := FORALL⟨t, i⟩.b;
  x := call fold_go(f, k, r, us, rP, fu);
  y := call fold_go(a, k + 1, r, us, rP, fu);
  z := call mk_forall(x, y);
  (fd, j, d) := call lf_find(h, k);
  u := call lf_put(h, k, z, fd, j);
  return z
}

/-- con-ron: ConRon/Arena/ExprOps.lean:2202-2215 ConRon.Arena.foldArmLet -/
@[no_expose, l_impl ConRon.Arena.foldArmLet]
def foldLet : FunDecl := lfn (h, k, r, us, rP, fu) locals (fd, j, d, t, i, f, a, b, x, y, w, z, u) {
  if k + 1 == 0 { abort };
  (fd, j, d) := call lf_find(h, k);
  if fd != 0 { return LMEMO.u64[j * 4 + 3] };
  t := ⟦h⟧.tier;
  i := ⟦h⟧.idx;
  f := LET⟨t, i⟩.ty;
  a := LET⟨t, i⟩.v;
  b := LET⟨t, i⟩.b;
  x := call fold_go(f, k, r, us, rP, fu);
  y := call fold_go(a, k, r, us, rP, fu);
  w := call fold_go(b, k + 1, r, us, rP, fu);
  z := call mk_let(x, y, w);
  (fd, j, d) := call lf_find(h, k);
  u := call lf_put(h, k, z, fd, j);
  return z
}

/-- con-ron: ConRon/Arena/ExprOps.lean:2217-2228 ConRon.Arena.foldArmProj -/
@[no_expose, l_impl ConRon.Arena.foldArmProj]
def foldProj : FunDecl := lfn (h, k, r, us, rP, fu) locals (fd, j, d, t, i, nm, ix, e, x, z, u) {
  (fd, j, d) := call lf_find(h, k);
  if fd != 0 { return LMEMO.u64[j * 4 + 3] };
  t := ⟦h⟧.tier;
  i := ⟦h⟧.idx;
  nm := PROJ⟨t, i⟩.n;
  ix := PROJ⟨t, i⟩.i;
  e := PROJ⟨t, i⟩.e;
  x := call fold_go(e, k, r, us, rP, fu);
  z := call mk_proj(nm, ix, x);
  (fd, j, d) := call lf_find(h, k);
  u := call lf_put(h, k, z, fd, j);
  return z
}

/-- con-ron: ConRon/Arena/ExprOps.lean:2257-2265 ConRon.Arena.foldPrefixFast -/
@[no_expose, l_impl ConRon.Arena.foldPrefixFast]
def foldEntry : FunDecl := lfn (r, us, rP, h, k, f) locals (x, u) {
  u := call lf_clear();
  x := call fold_go(h, k, r, us, rP, f);
  u := call lf_clear();
  return x & 4294967295
}

/-! ## The program -/

/-- The fold's own functions and everything they call, as one program (`liftProg`'s stores and
memo, `expr_view_ok`). -/
def foldProg : Prog :=
  [("prefix_node_b", prefixNodeBL), ("expr_view_ok", exprViewOkL), ("fold_go", foldGo),
    ("fold_app", foldApp), ("fold_lam", foldLam), ("fold_forall", foldForall),
    ("fold_let", foldLet), ("fold_proj", foldProj), ("fold_entry", foldEntry)] ++ liftProg

/-- What the specs need of the program: `foldProg`'s functions, by name. -/
abbrev FoldProg (p : Prog) : Prop := ProgHas p foldProg

end L.Arena
