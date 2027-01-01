module

public import ConAgua.Arena.Env
public import ConAgua.Arena.PinsNatOp
public import ConAgua.Arena.WhnfSpineArgs
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import Std.Tactic.BVDecide.Normalize.BitVec
public import Std.Tactic.BVDecide.Normalize.Prop
import Std.WP.Tactic
import Std.WP.Triple.SpecLemmas

@[expose] public section

/-!
# The `whnf` half of the whnf family: `whnf`, its loop, the literal/delta step, and their helpers

Twin: con-ron's `proof/ConRon/Arena/Core.lean`. L names and their twins:

| L | twin | notes |
|---|---|---|
| `whnf(mode, vis, d, e)` | the knot's `whnf` slot (`coreKnot`'s `whnf :=` field) | `whnfStuckTag`, the `whnfC` memo (`wh_find`/`wh_put`, array 98) |
| `whnf_loop(mode, vis, d, e)` | `whnfBody`/`whnfLoop` | an uncounted `while` (the `2^62` loop fuel is not counted in L) |
| `whnf_step(mode, vis, d, e)` | `whnfStep` | `(0, e)` done, `(1, e)` cont; `r.whnfCore false depth e` is `call whnf_core(mode, 0, vis, d, e)` |
| `reduce_nat(mode, vis, d, e)` | `reduceNat` | literal acceleration |
| `nat_bin_op_of_name(c)` | `natBinOpOfName?` | pin comparisons; the operation's word code (`natBinOpW`), `0` for none |
| `raw_nat_lit(h)` | `rawNatLit?` | `(flag, off, cnt)`: the literal's POOL slice |
| `nat_lit_supported(vis)` | `natLitSupported` | three `env_find` + the `nat_*_ok` triple |
| `nat_ind_ok(found, q)`, `nat_zero_ok(found, q)`, `nat_succ_ok(found, q)` | `natIndOk`, `natZeroOk`, `natSuccOk` | `(found, q)` is `find?`'s result |
| `const_e(n)` | `constE` | `intern_const(n, pin_word(52))` |
| `nat_lit_to_ctor(o, cnt)` | `natLitToConstructor` | `k = n - 1` via `nat_sub` with a pushed one-limb `1` |
| `lit_to_ctor_if_nat(vis, h)` | `litToCtorIfNat` | the `Nat`-literal flag is `CTL[160]` (`IFEnv.natLit`) |
| `unfold_definition(vis, e)` | `unfoldDefinition` | `get_app_fn`/`get_app_args`/`mk_app_n`; the level list's length read off `LSREC` directly (no `view_ls` L function exists) |
| `const_val_at(n, po, pl, value, us)` | `constValAt` | the `constValC` memo (`cv_find`/`cv_put`, array 103); a miss calls the stub `inst_lp` |

**A deviation from the twin's clause order**, a harmless simplification (same aborts, same
order of externally visible side effects): `view h`'s scratch check (`t != 0 && CTL.u64[1] == 0`) is
identical for every tag, so `raw_nat_lit` and `reduce_nat`'s inner `view f` hoist it once before
branching on the tag, instead of repeating it in each of the ten arms.

**The two kinds of `view h` the twin uses here** (DESIGN's "exactness", `WhnfSpine.lean`'s note):
`get_app_fn`/`unfold_definition`'s `hh.tag == ETag.const` tests the tag BEFORE viewing, so only the
matching arm's bound check is needed; `raw_nat_lit` and `reduce_nat`'s `view f` do not, so the L code
must perform the one bound check that the handle's OWN tag selects, for all ten tags (the other nine
arms only check and return `none`/fall through, as the twin's `_ => pure none` does).
-/

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Arena
set_option experimental.vcgen true

/-! ## Two more cache arrays, read directly on a memo hit -/

/-! ## The L code -/

/-- `const_e(n)`: `intern_const(n, pin_word(52))` (the empty level list). -/
-- con-ron: ConRon/Arena/CoreDefs.lean:108-112 ConRon.Arena.constE
@[no_expose, l_impl ConRon.Arena.constE]
def constEL : FunDecl := lfn (n) locals (us, r) {
  us := call pin_word(52);
  r := call intern_const(n, us);
  return r
}

/-- `nat_lit_to_ctor(o, cnt)`: the literal `n` (the POOL slice `(o, cnt)`) as a `Nat` constructor,
one layer: `Nat.zero` at `cnt == 0`, else `Nat.succ (lit (n - 1))` with `n - 1` computed by
`nat_pred_lit` (`NatArms.lean`: push a one-limb `1` at the pool top, `nat_sub`, `intern_lit`; this
function had those three steps inline, whnf-delta2 replaced them by the call, a behaviour-preserving
split that reuses `natPredLit`'s proof). -/
-- con-ron: ConRon/Arena/CoreDefs.lean:478-489 ConRon.Arena.natLitToConstructor
@[no_expose, l_impl ConRon.Arena.natLitToConstructor]
def natLitToCtorL : FunDecl := lfn (o, cnt) locals (z, r, s, sc, lh) {
  if cnt == 0 {
    z := call pin_at(2);
    r := call const_e(z);
    return r
  };
  s := call pin_at(3);
  sc := call const_e(s);
  lh := call nat_pred_lit(o, cnt);
  r := call mk_app(sc, lh);
  return r
}

/-- `nat_ind_ok(found, p)`: the stored `Nat` declaration at record `p` (`found == 0` is `none`) has
the expected shape: an `indInfo`, no level parameters, type `Sort 1`. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:491-497 ConRon.Arena.natIndOk
@[no_expose, l_impl ConRon.Arena.natIndOk]
def natIndOkL : FunDecl := lfn (found, p) locals (s1) {
  if found == 0 { return 0 };
  if EREC⦃p⦄ != 3 { return 0 };
  if EREC⦃p + ⟪CI.cv + CV.lpsLen⟫⦄ != 0 { return 0 };
  s1 := call pin_word(54);
  return u64(EREC⦃p + ⟪CI.cv + CV.type⟫⦄ == s1)
}

/-- `nat_zero_ok(found, p)`: the stored `Nat.zero` declaration has the expected shape: a `ctorInfo`,
no level parameters, type `Nat`. The twin interns `Nat` (`constE`) BEFORE it tests the level
parameters, so `const_e` is called before that test (an earlier version tested first and skipped the
interning, a divergence of the arena from the twin's state; whnf-delta2 reordered it). -/
-- con-ron: ConRon/Arena/CoreDefs.lean:499-506 ConRon.Arena.natZeroOk
@[no_expose, l_impl ConRon.Arena.natZeroOk]
def natZeroOkL : FunDecl := lfn (found, p) locals (nt, nc) {
  if found == 0 { return 0 };
  if EREC⦃p⦄ != 4 { return 0 };
  nt := call pin_at(1);
  nc := call const_e(nt);
  if EREC⦃p + ⟪CI.cv + CV.lpsLen⟫⦄ != 0 { return 0 };
  return u64(EREC⦃p + ⟪CI.cv + CV.type⟫⦄ == nc)
}

/-- `nat_succ_ok(found, p)`: the stored `Nat.succ` declaration has the expected (annotated) shape: a
`ctorInfo`, no level parameters, type `Nat → Nat`. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:508-520 ConRon.Arena.natSuccOk
@[no_expose, l_impl ConRon.Arena.natSuccOk]
def natSuccOkL : FunDecl := lfn (found, p) locals (nt, nc, ty, t, i, dom, body) {
  if found == 0 { return 0 };
  if EREC⦃p⦄ != 4 { return 0 };
  if EREC⦃p + ⟪CI.cv + CV.lpsLen⟫⦄ != 0 { return 0 };
  nt := call pin_at(1);
  nc := call const_e(nt);
  ty := EREC⦃p + ⟪CI.cv + CV.type⟫⦄;
  if ⟦ty⟧.tag != 6 { return 0 };
  (t, i) := node FORALL⟦ty⟧;
  dom := FORALL⟨t, i⟩.ty;
  body := FORALL⟨t, i⟩.b;
  if dom == nc && body == nc { return 1 };
  return 0
}

/-- `nat_lit_supported(vis)`: `Nat`/`Nat.zero`/`Nat.succ` are all stored with the expected shape. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:522-532 ConRon.Arena.natLitSupported
@[no_expose, l_impl ConRon.Arena.natLitSupported]
def natLitSupportedL : FunDecl :=
  lfn (vis) locals (nt, f, p, r, nz, f2, p2, r2, ns, f3, p3, r3) {
  nt := call pin_at(1);
  (f, p) := call env_find(nt, vis);
  r := call nat_ind_ok(f, p);
  if r == 0 { return 0 };
  nz := call pin_at(2);
  (f2, p2) := call env_find(nz, vis);
  r2 := call nat_zero_ok(f2, p2);
  if r2 == 0 { return 0 };
  ns := call pin_at(3);
  (f3, p3) := call env_find(ns, vis);
  r3 := call nat_succ_ok(f3, p3);
  return r3
}

/-- `lit_to_ctor_if_nat(vis, h)`: a `Nat`-literal major premise, converted to constructor form one
layer; one above the run's maximum size (`nat_size_refused` of its limb count, the twin's
`refuseBigNat`) rejects (`lit_to_ctor_if_nat`'s cheap tag test, as the twin's does, so no bound check is paid for a
non-`lit` handle). -/
-- con-ron: ConRon/Arena/CoreDefs.lean:603-617 ConRon.Arena.litToCtorIfNat
-- con-ron: ConRon/Arena/CoreDefs.lean:585-590 ConRon.Arena.refuseBigNat
@[no_expose, l_impl ConRon.Arena.litToCtorIfNat ConRon.Arena.refuseBigNat]
def litToCtorIfNatL : FunDecl :=
  lfn (vis, h) locals (tag, t, i, k, o, cnt, r) {
  tag := ⟦h⟧.tag;
  if tag != 8 { return h };
  (t, i) := node LIT⟦h⟧;
  k := LIT⟨t, i⟩.kind;
  if k != 0 { return h };
  if CTL.u64[160] == 0 { return h };
  o := LIT⟨t, i⟩.o;
  cnt := LIT⟨t, i⟩.l;
  r := call nat_size_refused(cnt);
  if r != 0 { fail R_THE_KERNEL_REFUSED };
  r := call nat_lit_to_ctor(o, cnt);
  return r
}

/-- `raw_nat_lit(h)`: a `Nat` literal reading of `h`, as a POOL slice `(flag, off, cnt)`:
`.lit (.natVal _)`'s own slice, or the empty slice (flag set) at `Nat.zero` (`pinNatZero` under
`emptyLevels`), else no match (flag clear). `h` is not tag-tested first (the twin's `view h` is
unconditional), so every one of the ten tags gets its own bound check; only `lit`/`const` read
further. A handle with a tag above `9` is no node (the twin's `view` fails on it): the last arm is
`proj` only, `abort` otherwise (whnf-delta2: added, so that the L code refines the twin on every
handle word; before, the last arm answered "no match" for the tags `10`‥`15` too). -/
-- con-ron: ConRon/Arena/CoreDefs.lean:619-629 ConRon.Arena.rawNatLit?
@[no_expose, l_impl ConRon.Arena.rawNatLit?]
def rawNatLitL : FunDecl := lfn (h) locals (tag, t, i, k, nz, el) {
  tag := ⟦h⟧.tag;
  t := ⟦h⟧.tier;
  i := ⟦h⟧.idx;
  if t != 0 && CTL.u64[1] == 0 { abort };
  if tag == 0 { if BVAR⟨t⟩.count <= i { abort }; return (0, 0, 0) };
  if tag == 1 { if FVAR⟨t⟩.count <= i { abort }; return (0, 0, 0) };
  if tag == 2 { if SORT⟨t⟩.count <= i { abort }; return (0, 0, 0) };
  if tag == 3 {
    if CONST⟨t⟩.count <= i { abort };
    nz := call pin_at(2);
    el := call pin_word(52);
    if CONST⟨t, i⟩.n == nz && CONST⟨t, i⟩.us == el {
      return (1, CTL.u64[0], 0)
    };
    return (0, 0, 0)
  };
  if tag == 4 { i := ⟦h⟧.aidx; if APP⟨t⟩.count <= i { abort }; return (0, 0, 0) };
  if tag == 5 { if LAM⟨t⟩.count <= i { abort }; return (0, 0, 0) };
  if tag == 6 { if FORALL⟨t⟩.count <= i { abort }; return (0, 0, 0) };
  if tag == 7 { if LET⟨t⟩.count <= i { abort }; return (0, 0, 0) };
  if tag == 8 {
    if LIT⟨t⟩.count <= i { abort };
    k := LIT⟨t, i⟩.kind;
    if k == 0 { return (1, LIT⟨t, i⟩.o, LIT⟨t, i⟩.l) };
    return (0, 0, 0)
  };
  if tag != 9 { abort };
  if PROJ⟨t⟩.count <= i { abort };
  return (0, 0, 0)
}

/-- `nat_bin_op_of_name(c)`: the binary `Nat` operation named `c`, as its word code (`natBinOpW`,
`NatArms.lean`), `0` for none: fourteen comparisons in the twin's order. The pin table read inline
(`PINS.u64[14 + k]` for the operation of code `k`) rather than fourteen `pin_at` calls: the same
values, one bound check instead of fourteen. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1991-2009 ConRon.Arena.natBinOpOfName?
@[no_expose, l_impl ConRon.Arena.natBinOpOfName?]
def natBinOpOfNameL : FunDecl := lfn (c) locals () {
  if PINS.u64[0] == 0 { abort };
  if c == PINS.u64[15] { return 1 };
  if c == PINS.u64[16] { return 2 };
  if c == PINS.u64[17] { return 3 };
  if c == PINS.u64[18] { return 4 };
  if c == PINS.u64[19] { return 5 };
  if c == PINS.u64[20] { return 6 };
  if c == PINS.u64[21] { return 7 };
  if c == PINS.u64[22] { return 8 };
  if c == PINS.u64[23] { return 9 };
  if c == PINS.u64[24] { return 10 };
  if c == PINS.u64[25] { return 11 };
  if c == PINS.u64[26] { return 12 };
  if c == PINS.u64[27] { return 13 };
  if c == PINS.u64[28] { return 14 };
  return 0
}

/-- `const_val_at(n, po, pl, value, us)`: a stored definition's value at the universe instantiation
`us`, memoized on `(n, us)` (`cv_find`/`cv_put`, array 103); a miss calls the stub `inst_lp(po, pl,
us, value)` (the level parameters `(po, pl)` the slice of name handles at the constant's record). -/
-- con-ron: ConRon/Arena/CoreDefs.lean:176-190 ConRon.Arena.constValAt
@[no_expose, l_impl ConRon.Arena.constValAt]
def constValAtL : FunDecl := lfn (n, po, pl, value, us) locals (fd, j, dd, r, z) {
  (fd, j, dd) := call cv_find(n, us);
  if fd != 0 { return CV.u64[j * 4 + 3] };
  r := call inst_lp(po, pl, us, value);
  (fd, j, dd) := call cv_find(n, us);
  z := call cv_put(n, us, r, fd, j);
  return r
}

/-- `lams_upto(m, e)`: the number of leading λs of `e`, counted up to `m`, walking at most `m`
binders (`lam_body`'s loop, counting). -/
-- con-ron: ConRon/Arena/ExprOps.lean:1373-1386 ConRon.Arena.lamsUpto
@[no_expose, l_impl ConRon.Arena.lamsUpto]
def lamsUptoL : FunDecl := lfn (m, e) locals (i, t, x) {
  i := 0;
  for i < m {
    if ⟦e⟧.tag != 5 { return i };
    (t, x) := node LAM⟦e⟧;
    e := LAM⟨t, x⟩.b
  };
  return m
}

/-- `const_body_at(n, po, pl, value, us, j)`: a stored definition's value's body under its first `j`
leading λs (`lam_body`) at the universe instantiation `us` (the stub `inst_lp`, on that body only),
memoized on `cbSch`'s key `(n, us ||| j << 32)`. A count from `2 ^ 32` on aborts, a fixed capacity
of the key (the count is at most the number of arguments on the stack). The probe is repeated after
the walks, as `const_val_at` does. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:192-209 ConRon.Arena.constBodyAt
@[no_expose, l_impl ConRon.Arena.constBodyAt]
def constBodyAtL : FunDecl :=
  lfn (n, po, pl, value, us, j) locals (k2, fd, jj, dd, b, r, dum) {
  if j >> 32 != 0 { abort };
  k2 := us | (j << 32);
  (fd, jj, dd) := call cb_find(n, k2);
  if fd != 0 { return cbSch.arr.u64[jj * 4 + 3] };
  b := call lam_body(j, value);
  r := call inst_lp(po, pl, us, b);
  (fd, jj, dd) := call cb_find(n, k2);
  dum := call cb_put(n, k2, r, fd, jj);
  return r
}

/-- `head_beta(e)`: the application `e` with the leading λs of its head applied to its arguments,
all at once, as many as there are arguments for (`inst_list` from the stack slice, then the rest
applied by `mk_app_n_from`); `e` itself where the head has none. The slice `get_app_args` pushes is
dropped again before returning. -/
-- con-ron: ConRon/Arena/Core.lean:77-89 ConRon.Arena.headBeta
-- con-ron: ConRon/Arena/LoopSpec.lean:38-41 ConRon.Arena.clampTo
@[no_expose, l_impl ConRon.Arena.headBeta]
def headBetaL : FunDecl := lfn (e) locals (v, top, ao, an, j, q, b, r, r2) {
  v := call get_app_fn(e);
  top := CTL.u64[136];
  (ao, an) := call get_app_args(e);
  j := call lams_upto(an, v);
  if j == 0 { CTL.u64[136] := top; return e };
  if j < an { q := j } else { q := an };
  b := call lam_body(j, v);
  r := call inst_list(b, ao, q, 0);
  r2 := call mk_app_n_from(r, ao, an, q);
  CTL.u64[136] := top;
  return r2
}

/-- `unfold_defn_body(e, n, po, pl, value, us)`: `unfold_definition`'s tail once the head is the
stored definition `n` at levels `us` of its arity, outside the loops (the twin's `opn = false`: no
prefix is open, `prefixOpen` is `false`, and `headRedex` β-reduces a value that is itself a redex).
At `m` arguments and `j = min k m` of the value's `k` leading λs: without a β step the value
(`const_val_at`) applied to the spine, through `head_beta` where the value is an application; else
the body under `j` λs (`const_body_at`) with the first `j` arguments substituted from the stack slice
(`inst_list`) and the others applied (`mk_app_n_from`, up to `min m n`, the twin's `clampTo`). The
slice `get_app_args` pushes is dropped again before returning. -/
-- con-ron: ConRon/Arena/Core.lean:109-135 ConRon.Arena.unfoldDefinitionAt
-- con-ron: ConRon/Arena/Core.lean:91-98 ConRon.Arena.headRedex
-- con-ron: ConRon/Arena/Core.lean:100-107 ConRon.Arena.prefixOpen
-- con-ron: ConRon/Arena/LoopSpec.lean:38-41 ConRon.Arena.clampTo
-- con-ron: ConRon/Arena/LoopSpec.lean:65-71 ConRon.Arena.mkAppRange
@[no_expose, l_impl ConRon.Arena.unfoldDefinitionAt ConRon.Arena.headRedex ConRon.Arena.prefixOpen
  ConRon.Arena.mkAppRange]
def unfoldDefnBodyL : FunDecl :=
  lfn (e, n, po, pl, value, us) locals (m, hd, j, v, top, ao, an, r, q, hi, b, r2) {
  (m, hd) := call app_count_at(e, 4000000000);
  j := call lams_upto(m, value);
  top := CTL.u64[136];
  if j == 0 {
    v := call const_val_at(n, po, pl, value, us);
    (ao, an) := call get_app_args(e);
    r := call mk_app_n(v, ao, an);
    CTL.u64[136] := top;
    if ⟦v⟧.tag == 4 { r := call head_beta(r) };
    return (1, r)
  };
  b := call const_body_at(n, po, pl, value, us, j);
  (ao, an) := call get_app_args(e);
  if j < an { q := j } else { q := an };
  r := call inst_list(b, ao, q, 0);
  if m == j { CTL.u64[136] := top; return (1, r) };
  if m < an { hi := m } else { hi := an };
  r2 := call mk_app_n_from(r, ao, hi, q);
  CTL.u64[136] := top;
  return (1, r2)
}

/-- `unfold_defn_at(e, n, us, p)`: the second half of `unfold_definition`, once the head constant
`n` (at levels `us`) has a `defnInfo` record at `p`: the level count must agree, then
`unfold_defn_body`. The level-argument list's length is read directly off `LSREC` (the twin's
`viewLsLen`), after `ls_node`'s own tag test (a level-list handle has tag `0`; the twin fails on
any other tag, so the L code aborts there). -/
-- con-ron: ConRon/Arena/Core.lean:137-162 ConRon.Arena.unfoldDefinition
@[no_expose] def unfoldDefnAtL : FunDecl :=
  lfn (e, n, us, p) locals (tu, iu, usl, lpl, po, value, fl, r) {
  if ⟦us⟧.tag != 0 { abort };
  (tu, iu) := node LVLS⟦us⟧;
  usl := LVLS⟨tu, iu⟩.l;
  lpl := EREC⦃p + ⟪CI.cv + CV.lpsLen⟫⦄;
  if usl != lpl { return (0, 0) };
  po := EREC⦃p + ⟪CI.cv + CV.lpsOff⟫⦄;
  value := EREC⦃p + ⟪CI.defnValue⟫⦄;
  (fl, r) := call unfold_defn_body(e, n, po, lpl, value, us);
  return (fl, r)
}

/-- `unfold_definition(vis, e)`: unfold the application of a definition at the head, one step,
with the β steps at its value's leading λs taken at once (the second half is `unfold_defn_at`, a
behaviour-preserving split, whnf-delta2). The twin's `opn` is `false` at every call outside the
loops, so the L function has no such argument. -/
-- con-ron: ConRon/Arena/Core.lean:137-162 ConRon.Arena.unfoldDefinition
@[no_expose, l_impl ConRon.Arena.unfoldDefinition]
def unfoldDefinitionL : FunDecl :=
  lfn (vis, e) locals (hh, t, i, n, us, found, p, fl, r) {
  hh := call get_app_fn(e);
  if ⟦hh⟧.tag != 3 { return (0, 0) };
  (t, i) := node CONST⟦hh⟧;
  n := CONST⟨t, i⟩.n;
  us := CONST⟨t, i⟩.us;
  (found, p) := call env_find(n, vis);
  if found == 0 { return (0, 0) };
  if EREC⦃p⦄ != 1 { return (0, 0) };
  (fl, r) := call unfold_defn_at(e, n, us, p);
  return (fl, r)
}

/-- `nat_succ_lit(o, cnt)`: the literal `n + 1`, for the POOL slice `(o, cnt)` of `n`: push a
one-limb `1` at the pool top, `nat_add_lit`. (`reduce_nat`'s `Nat.succ` arm, as its own function:
a behaviour-preserving split, whnf-delta2.) -/
-- con-ron: ConRon/Arena/Core.lean:352-401 ConRon.Arena.reduceNat
@[no_expose] def natSuccLitL : FunDecl := lfn (o, cnt) locals (oo, xh, pt, pb) {
  oo := CTL.u64[0];
  pt := ⦃oo⦄.tier;
  pb := ⦃oo⦄.idx;
  if len(POOL⟨pt⟩) <= pb { abort };
  POOL⟨pt⟩[pb] := 1;
  CTL.u64[0] := oo + 1;
  xh := call nat_add_lit(o, cnt, oo, 1);
  return xh
}

/-- `reduce_nat_succ(mode, vis, d, b)`: the `Nat.succ` arm of `reduce_nat`, once the head constant
of `Nat.succ b` is known to be `Nat.succ` (at the empty levels) and the literal's constants stored:
`b` is head-normalised and, if a literal `n`, answered by the literal `n + 1`. (A
behaviour-preserving split of `reduce_nat`, whnf-delta2.) -/
-- con-ron: ConRon/Arena/Core.lean:352-401 ConRon.Arena.reduceNat
@[no_expose] def reduceNatSuccL : FunDecl :=
  lfn (mode, vis, d, b) locals (wb, fl1, o1, cnt1, xh) {
  wb := call whnf(mode, vis, d, b);
  (fl1, o1, cnt1) := call raw_nat_lit(wb);
  if fl1 == 0 { return (0, 0) };
  xh := call nat_succ_lit(o1, cnt1);
  if xh >> 63 != 0 { fail R_THE_KERNEL_REFUSED };
  return (1, xh)
}

/-- `reduce_nat_op(mode, vis, d, op, a, b)`: the binary operation of code `op` (`natBinOpW`) on two
literals (`a`, then `b`, head-normalised; the second only if the first is a literal). (A split of
`reduce_nat`, whnf-delta2.) The result is normalised to a flag word `0`/`1` and a 32-bit handle
word (`decOpt` reads the same value): `nat_bin_op_result`'s refinement says nothing about its
words' high bits, and the callers compute with them (lane `whnf2`). A refusal arrives as a
sentinel handle (`NatSized.lean`) and fails here with the twin's message. -/
-- con-ron: ConRon/Arena/Core.lean:352-401 ConRon.Arena.reduceNat
@[no_expose] def reduceNatOpL : FunDecl :=
  lfn (mode, vis, d, op, a, b) locals (wa, fl1, o1, cnt1, wb, fl2, o2, cnt2, rf, rh) {
  wa := call whnf(mode, vis, d, a);
  (fl1, o1, cnt1) := call raw_nat_lit(wa);
  if fl1 == 0 { return (0, 0) };
  wb := call whnf(mode, vis, d, b);
  (fl2, o2, cnt2) := call raw_nat_lit(wb);
  if fl2 == 0 { return (0, 0) };
  (rf, rh) := call nat_bin_op_result(op, o1, cnt1, o2, cnt2);
  if rf == 2 {
    if rh == 9223372036854775810 { fail R_THE_KERNEL_REFUSED_TO };
    if rh == 9223372036854775811 { fail R_THE_KERNEL_REFUSED_TO_EVALUATE };
    if rh == 9223372036854775812 { fail R_THE_KERNEL_REFUSED_TO_EVALUATE_NAT };
    fail R_THE_KERNEL_REFUSED
  };
  return (u64(rf != 0), rh & 4294967295)
}

/-- `reduce_nat_k(mode, vis, d, f, b)`: `reduce_nat`'s arm for an application `f b` whose head `f` is a
constant: at the empty levels, `reduce_nat_succ` at `Nat.succ` where the `Nat`-literal flag
`CTL[160]` is set (the twin's `c == ns && fe.natLit`), else `reduce_nat_byte_size` at
`ByteArray.size`. (A split of `reduce_nat`, whnf-delta2.) -/
-- con-ron: ConRon/Arena/Core.lean:352-401 ConRon.Arena.reduceNat
@[no_expose] def reduceNatKL : FunDecl :=
  lfn (mode, vis, d, f, b) locals (t2, i2, c, us, el, ns, sz, rf, rh) {
  t2 := ⟦f⟧.tier;
  i2 := ⟦f⟧.idx;
  if CONST⟨t2⟩.count <= i2 { abort };
  c := CONST⟨t2, i2⟩.n;
  us := CONST⟨t2, i2⟩.us;
  el := call pin_word(52);
  if us != el { return (0, 0) };
  ns := call pin_at(3);
  if c == ns && CTL.u64[160] != 0 {
    (rf, rh) := call reduce_nat_succ(mode, vis, d, b);
    return (rf, rh)
  };
  sz := call pin_at(61);
  if c == sz {
    (rf, rh) := call reduce_nat_byte_size(mode, vis, d, b);
    return (rf, rh)
  };
  return (0, 0)
}

/-- `reduce_nat_byte_size(mode, vis, d, b)`: `ByteArray.size` on `b` (official
`reduce_byte_array_size`): `b` head-normalised; at a byte array literal, its length (the record's
slice length) as a `Nat` literal, where its support is stored (`byte_lit_stored`, read after the
literal test). -/
-- con-ron: ConRon/Arena/Core.lean:315-330 ConRon.Arena.reduceNatByteSize
-- con-ron: ConRon/Arena/CoreDefs.lean:1974-1983 ConRon.Arena.rawByteLit?
@[no_expose, l_impl ConRon.Arena.reduceNatByteSize ConRon.Arena.rawByteLit?]
def reduceNatByteSizeL : FunDecl :=
  lfn (mode, vis, d, b) locals (w, t, i, l, ok, r) {
  w := call whnf(mode, vis, d, b);
  if ⟦w⟧.tag != 8 { return (0, 0) };
  (t, i) := node LIT⟦w⟧;
  if LIT⟨t, i⟩.kind != 2 { return (0, 0) };
  l := LIT⟨t, i⟩.l;
  ok := call byte_lit_stored(vis);
  if ok == 0 { return (0, 0) };
  r := call rom_lit(l);
  return (1, r)
}

/-- `reduce_nat_byte_get(mode, vis, d, a, b)`: `ByteArray.getAsNat!` on `a` and `b` (official
`reduce_byte_array_get_as_nat`): `a` head-normalised to a byte array literal first, `b` only then,
to a `Nat` literal `i`; the guard after both literal tests; the byte at `i` (`0` out of bounds:
`byteGetAsNat`) as a `Nat` literal. The index's limbs are normalised, so a literal of two limbs or
more is at least `2 ^ 64`, past every slice; one of no limbs is `0`. -/
-- con-ron: ConRon/Arena/Core.lean:332-350 ConRon.Arena.reduceNatByteGet
-- con-ron: ConRon/Arena/CoreDefs.lean:1985-1989 ConRon.Arena.byteGetAsNat
-- con-ron: ConRon/Arena/CoreDefs.lean:1974-1983 ConRon.Arena.rawByteLit?
@[no_expose, l_impl ConRon.Arena.reduceNatByteGet ConRon.Arena.byteGetAsNat ConRon.Arena.rawByteLit?]
def reduceNatByteGetL : FunDecl :=
  lfn (mode, vis, d, a, b) locals (wa, t, i, o, l, wb, fl, o2, c2, ok, ix, v, r) {
  wa := call whnf(mode, vis, d, a);
  if ⟦wa⟧.tag != 8 { return (0, 0) };
  (t, i) := node LIT⟦wa⟧;
  if LIT⟨t, i⟩.kind != 2 { return (0, 0) };
  o := LIT⟨t, i⟩.o;
  l := LIT⟨t, i⟩.l;
  wb := call whnf(mode, vis, d, b);
  (fl, o2, c2) := call raw_nat_lit(wb);
  if fl == 0 { return (0, 0) };
  ok := call byte_lit_stored(vis);
  if ok == 0 { return (0, 0) };
  v := 0;
  if c2 <= 1 {
    ix := 0;
    if c2 == 1 { ix := POOL⦃o2⦄ };
    if ix < l { v := POOL⦃o + ix⦄ }
  };
  r := call rom_lit(v);
  return (1, r)
}

/-- `reduce_nat_ap(mode, vis, d, f, b)`: `reduce_nat`'s arm for an application `f b` whose head `f`
is itself an application `g a`: for a constant `g` at the empty levels that names a binary
operation (`nat_bin_op_of_name`), `reduce_nat_op`. (A split of `reduce_nat`, whnf-delta2.) -/
-- con-ron: ConRon/Arena/Core.lean:352-401 ConRon.Arena.reduceNat
@[no_expose] def reduceNatApL : FunDecl :=
  lfn (mode, vis, d, f, b) locals (t2, i2, g, a, t3, i3, c, us, el, op, gt, rf, rh) {
  t2 := ⟦f⟧.tier;
  i2 := ⟦f⟧.aidx;
  if APP⟨t2⟩.count <= i2 { abort };
  g := APP⟨t2, i2⟩.f;
  a := APP⟨t2, i2⟩.a;
  if ⟦g⟧.tag != 3 { return (0, 0) };
  (t3, i3) := node CONST⟦g⟧;
  c := CONST⟨t3, i3⟩.n;
  us := CONST⟨t3, i3⟩.us;
  el := call pin_word(52);
  if us != el { return (0, 0) };
  op := call nat_bin_op_of_name(c);
  if op == 0 {
    gt := call pin_at(62);
    if c == gt {
      (rf, rh) := call reduce_nat_byte_get(mode, vis, d, a, b);
      return (rf, rh)
    };
    return (0, 0)
  };
  (rf, rh) := call reduce_nat_op(mode, vis, d, op, a, b);
  return (rf, rh)
}

/-- `reduce_nat_head(mode, vis, d, f, b)`: `reduce_nat` on the application `f b`, by the tag of its
head `f` (`view f` is not tag-tested first, so all ten tags get their bound check; only `const` and
`app` do more). A handle with a tag above `9` is no node: `abort`. (A split of `reduce_nat`,
whnf-delta2.) -/
-- con-ron: ConRon/Arena/Core.lean:352-401 ConRon.Arena.reduceNat
@[no_expose] def reduceNatHeadL : FunDecl :=
  lfn (mode, vis, d, f, b) locals (tag2, t2, i2, rf, rh) {
  tag2 := ⟦f⟧.tag;
  t2 := ⟦f⟧.tier;
  i2 := ⟦f⟧.idx;
  if t2 != 0 && CTL.u64[1] == 0 { abort };
  if tag2 == 3 {
    (rf, rh) := call reduce_nat_k(mode, vis, d, f, b);
    return (rf, rh)
  };
  if tag2 == 4 {
    (rf, rh) := call reduce_nat_ap(mode, vis, d, f, b);
    return (rf, rh)
  };
  if tag2 == 0 { if BVAR⟨t2⟩.count <= i2 { abort }; return (0, 0) };
  if tag2 == 1 { if FVAR⟨t2⟩.count <= i2 { abort }; return (0, 0) };
  if tag2 == 2 { if SORT⟨t2⟩.count <= i2 { abort }; return (0, 0) };
  if tag2 == 5 { if LAM⟨t2⟩.count <= i2 { abort }; return (0, 0) };
  if tag2 == 6 { if FORALL⟨t2⟩.count <= i2 { abort }; return (0, 0) };
  if tag2 == 7 { if LET⟨t2⟩.count <= i2 { abort }; return (0, 0) };
  if tag2 == 8 { if LIT⟨t2⟩.count <= i2 { abort }; return (0, 0) };
  if tag2 != 9 { abort };
  if PROJ⟨t2⟩.count <= i2 { abort };
  return (0, 0)
}

/-- `reduce_nat(mode, vis, d, e)`: the binary literal acceleration run in the `whnf` loop before
delta-unfolding (`Nat.succ` on a literal, then the binary operations). `view f` (the application's head)
is not tag-tested first, so all ten tags get their bound check; only `const`/`app` do more.
The `Nat.succ` arm reads the `Nat`-literal flag `CTL[160]` after the name test (the twin's
`c == ns && fe.natLit`). The body
after the application test is `reduce_nat_head`, whose arms are `reduce_nat_k` / `reduce_nat_ap`, and
those `reduce_nat_succ`, `reduce_nat_op` (behaviour-preserving splits,
whnf-delta2). -/
-- con-ron: ConRon/Arena/Core.lean:352-401 ConRon.Arena.reduceNat
@[no_expose, l_impl ConRon.Arena.reduceNat]
def reduceNatL : FunDecl :=
  lfn (mode, vis, d, e) locals (t, i, f, b, rf, rh) {
  if ⟦e⟧.tag != 4 { return (0, 0) };
  (t, i) := node APP⟦e⟧;
  f := APP⟨t, i⟩.f;
  b := APP⟨t, i⟩.a;
  (rf, rh) := call reduce_nat_head(mode, vis, d, f, b);
  return (rf, rh)
}

/-- `whnf_step(mode, vis, d, e)`: one iteration of the reduction loop (`decStep`): head-normalize
without delta, try literal acceleration, unfold one definition. A literal the acceleration computed
is the answer at once (`(0, e2)`: done); any other reduct (a `Bool` constructor) continues. -/
-- con-ron: ConRon/Arena/Core.lean:2931-2949 ConRon.Arena.whnfStep
@[no_expose, l_impl ConRon.Arena.whnfStep]
def whnfStepL : FunDecl := lfn (mode, vis, d, e) locals (e1, fl, e2, fl2, e3) {
  e1 := call whnf_core(mode, 0, vis, d, e);
  (fl, e2) := call reduce_nat(mode, vis, d, e1);
  if fl != 0 {
    if ⟦e2⟧.tag == 8 { return (0, e2) };
    return (1, e2)
  };
  (fl2, e3) := call unfold_definition(vis, e1);
  if fl2 != 0 { return (1, e3) };
  return (0, e1)
}

/-- The loop of `whnf_loop`, named for its spec (`WhnfDeltaSlot.lean`). -/
def whnfLoopB : Stmt := lblk (mode, vis, d, e, fl, x) {
  while 0 == 0 {
    (fl, x) := call whnf_step(mode, vis, d, e);
    if fl == 0 { return x };
    e := x
  }
}

/-- `whnf_loop(mode, vis, d, e)`: the reduction loop, iterating `whnf_step` on its own (effectively
unbounded, `2^62`) step budget — an uncounted L `while` (the convention: the twin's loop fuels are
not counted in L, since an L `while` already costs L fuel per iteration). -/
-- con-ron: ConRon/Arena/Core.lean:2962-2965 ConRon.Arena.whnfBody
@[no_expose, l_impl ConRon.Arena.whnfBody]
def whnfLoopL : FunDecl := lfn (mode, vis, d, e) locals (fl, x) {
  ⟪whnfLoopB⟫;
  abort
}

/-- `whnf(mode, vis, d, e)`: the knot's `whnf` slot. The six stuck tags (`sort`, `fvar`, `lam`,
`forallE`, `lit`; `whnfStuckTag`) return `e` untouched; else the `whnfC` memo at the current
eager bit (the mode's, `((mode >> 1) & 1) << 32`, array 98): a hit returns the stored handle, a miss runs `whnf_loop`,
probes again (the loop may have changed the table) and inserts. -/
-- con-ron: ConRon/Arena/Core.lean:1534-1549 ConRon.Arena.whnfStuckTag
@[no_expose, l_impl ConRon.Arena.whnfStuckTag]
def whnfL : FunDecl := lfn (mode, vis, d, e) locals (t, fd, j, dd, x, z) {
  t := ⟦e⟧.tag;
  if t == 2 || t == 1 || t == 5 || t == 6 || t == 8 { return e };
  (fd, j, dd) := call wh_find(e, ((mode >> 1) & 1) << 32);
  if fd != 0 { return WH.u64[j * 4 + 3] };
  x := call whnf_loop(mode, vis, d, e);
  (fd, j, dd) := call wh_find(e, ((mode >> 1) & 1) << 32);
  z := call wh_put(e, ((mode >> 1) & 1) << 32, x, fd, j);
  return x
}

/-! ## The program -/

/-- What the specs in this file need of a program: this file's own sixteen functions, and the
external functions they call by name (`whnf_core` is the one callee covered instead by `KnotOK`,
since it is the knot's own slot and its L code is another agent's). -/
structure WhnfDeltaProg (p : Prog) : Prop where
  whnf : p.lookup "whnf" = some whnfL
  whnfLoop : p.lookup "whnf_loop" = some whnfLoopL
  whnfStep : p.lookup "whnf_step" = some whnfStepL
  reduceNat : p.lookup "reduce_nat" = some reduceNatL
  reduceNatHead : p.lookup "reduce_nat_head" = some reduceNatHeadL
  reduceNatK : p.lookup "reduce_nat_k" = some reduceNatKL
  reduceNatAp : p.lookup "reduce_nat_ap" = some reduceNatApL
  reduceNatSucc : p.lookup "reduce_nat_succ" = some reduceNatSuccL
  reduceNatOp : p.lookup "reduce_nat_op" = some reduceNatOpL
  reduceNatByteSize : p.lookup "reduce_nat_byte_size" = some reduceNatByteSizeL
  reduceNatByteGet : p.lookup "reduce_nat_byte_get" = some reduceNatByteGetL
  natBinOpOfName : p.lookup "nat_bin_op_of_name" = some natBinOpOfNameL
  rawNatLit : p.lookup "raw_nat_lit" = some rawNatLitL
  natLitSupported : p.lookup "nat_lit_supported" = some natLitSupportedL
  natIndOk : p.lookup "nat_ind_ok" = some natIndOkL
  natZeroOk : p.lookup "nat_zero_ok" = some natZeroOkL
  natSuccOk : p.lookup "nat_succ_ok" = some natSuccOkL
  constE : p.lookup "const_e" = some constEL
  natLitToCtor : p.lookup "nat_lit_to_ctor" = some natLitToCtorL
  natSuccLit : p.lookup "nat_succ_lit" = some natSuccLitL
  sizeBytes : p.lookup "size_bytes" = some sizeBytesL
  natSizeRefused : p.lookup "nat_size_refused" = some natSizeRefusedL
  litToCtorIfNat : p.lookup "lit_to_ctor_if_nat" = some litToCtorIfNatL
  unfoldDefinition : p.lookup "unfold_definition" = some unfoldDefinitionL
  unfoldDefnAt : p.lookup "unfold_defn_at" = some unfoldDefnAtL
  constValAt : p.lookup "const_val_at" = some constValAtL
  pinAt : p.lookup "pin_at" = some pinAtL
  pinWord : p.lookup "pin_word" = some pinWordL
  envFind : p.lookup "env_find" = some envFindL
  getAppFn : p.lookup "get_app_fn" = some getAppFnL
  getAppArgs : p.lookup "get_app_args" = some getAppArgsL
  mkAppN : p.lookup "mk_app_n" = some mkAppNL
  mkApp : p.lookup "mk_app" = some mkApp
  internConst : p.lookup "intern_const" = some internConst
  internLit : p.lookup "intern_lit" = some internLit
  natSub : p.lookup "nat_sub" = some natSub
  natAddLit : p.lookup "nat_add_lit" = some natAddLit
  natBinOpResult : p.lookup "nat_bin_op_result" = some natBinOpResultL
  whFind : p.lookup "wh_find" = some (memoFindG whSch)
  whPut : p.lookup "wh_put" = some (memoPutG whSch)
  cvFind : p.lookup "cv_find" = some (memoFindG cvSch)
  cvPut : p.lookup "cv_put" = some (memoPutG cvSch)
  cbFind : p.lookup "cb_find" = some (memoFindG cbSch)
  cbPut : p.lookup "cb_put" = some (memoPutG cbSch)
  lamsUpto : p.lookup "lams_upto" = some lamsUptoL
  constBodyAt : p.lookup "const_body_at" = some constBodyAtL
  headBeta : p.lookup "head_beta" = some headBetaL
  unfoldDefnBody : p.lookup "unfold_defn_body" = some unfoldDefnBodyL

/-! ## Lifting a read-only, memory-unchanged triple into `CoreSpec`

For a function whose twin action neither changes `AState` nor the L code's memory, `CoreAfter`'s
existential is witnessed by the very same maps (`KeptAll.refl`, `StackKept.refl`): the recipe
`flushCaches_refinesC` (`CoreRefine.lean`) uses for a state-changing function, specialised to one
that does not change anything. -/
theorem CoreSpec.of_pure {α : Type} [Inhabited α] (p : Prog) (n : Nat) (f : FnName)
    (args : List Word) (T : AM α) (dec : List Word → α) (s₀ : St) (a₀ : AState)
    (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv) (MM : ModeMaps) (eb : Word)
    (ok : List Word → Prop)
    (hC : CoreS dn s₀.mem a₀ vis fe MM eb) (hok : AM.ok T a₀) (hst : AM.st T a₀ = a₀)
    (htrip : ⦃fun s => s = s₀⦄
      invoke p (exec p n) f args
      ⦃fun r s' => LocEq s' s₀ ∧ s'.mem = s₀.mem ∧ AM.res T a₀ = dec r ∧ ok r; ⊤⦄) :
    CoreSpec p n f args T dec s₀ a₀ dn vis fe MM eb ok := by
  apply L.M.triple_of_run
  intro s r s' hs hrun
  obtain ⟨hloc, hmem, hres, hokr⟩ := L.M.of_run (P := fun s => s = s₀) hs hrun htrip
  subst hs
  refine ⟨hloc, hok, ⟨MM, ?_, KeptAll.refl _ _, ?_⟩, hres, hokr⟩
  · rw [hst, hmem]; exact hC
  · rw [hmem]; exact StackKept.refl _

/-! ## The specs

Plain `CoreSpec` for every function that neither calls the knot nor loops; a named, `F`-quantified
(and, for `whnf_loop`, additionally loop-fuel-`K`-quantified) `Prop` for the three that call
`whnf`/`whnf_core`, in `WhnfCoreSlot`/`WhnfSlot`'s own shape; `whnf` itself is `WhnfSlot` (already
in `WhnfBase.lean`). `nat_bin_op_of_name` is proved here (`CoreSpec.of_pure` plus its pins
read, `natBinOpOfName_run`); the others in `WhnfDeltaRefine*.lean`. -/

section specs
variable (p : Prog) (hp : WhnfDeltaProg p)

/-- `natBinOpOfName?` with its pins read: word `w k` is the absolute `PINS` word `k`
(`natBinOpOfNameL`'s reads): the operation of code `k` (`natBinOpW`) at word `14 + k`. -/
def natBinOpOfSel (w : Nat → Word) (c : Word) : Option NatBinOp :=
  if c = w 15 then some .add else if c = w 16 then some .sub
  else if c = w 17 then some .mul else if c = w 18 then some .pow
  else if c = w 19 then some .beq else if c = w 20 then some .ble
  else if c = w 21 then some .div else if c = w 22 then some .mod
  else if c = w 23 then some .gcd else if c = w 24 then some .land
  else if c = w 25 then some .lor else if c = w 26 then some .xor
  else if c = w 27 then some .shiftLeft else if c = w 28 then some .shiftRight
  else none

/-- **`natBinOpOfName?`'s pins read**: under a filled table, the fourteen pin reads are the
related words, and the handle comparisons are word comparisons. -/
theorem natBinOpOfName_run {m : Mem} {a : AState} (h : PinsFull m a.pins) (c : Word)
    (hc : HW c) :
    (natBinOpOfName? (decI c)).run a = .ok (natBinOpOfSel (pinW m) c, a) := by
  have hb : ∀ i, i < 48 →
      ((decI c : NIdx) == decI (pinW m (1 + i))) = decide (c = pinW m (1 + i)) :=
    fun i hi => decI_beq _ _ hc (h.names_lt i hi)
  simp only [natBinOpOfName?, natAddName, natSubName, natMulName, natPowName, natBeqName,
    natBleName, natDivName, natModName, natGcdName, natLandName, natLorName, natXorName,
    natShiftLeftName, natShiftRightName, pinNatAdd, pinNatSub, pinNatMul, pinNatPow, pinNatBeq,
    pinNatBle, pinNatDiv, pinNatMod, pinNatGcd, pinNatLand, pinNatLor, pinNatXor,
    pinNatShiftLeft, pinNatShiftRight, PIN_NAT_ADD, PIN_NAT_SUB, PIN_NAT_MUL, PIN_NAT_POW,
    PIN_NAT_BEQ, PIN_NAT_BLE, PIN_NAT_DIV, PIN_NAT_MOD, PIN_NAT_GCD, PIN_NAT_LAND, PIN_NAT_LOR,
    PIN_NAT_XOR, PIN_NAT_SHIFT_LEFT, PIN_NAT_SHIFT_RIGHT, pinAt_bind_run h, Nat.reduceAdd,
    Nat.reduceLT]
  have e16 : (decI c == (decI (pinW m 15) : NIdx)) = decide (c = pinW m 15) := hb 14 (by decide)
  have e17 : (decI c == (decI (pinW m 16) : NIdx)) = decide (c = pinW m 16) := hb 15 (by decide)
  have e18 : (decI c == (decI (pinW m 17) : NIdx)) = decide (c = pinW m 17) := hb 16 (by decide)
  have e19 : (decI c == (decI (pinW m 18) : NIdx)) = decide (c = pinW m 18) := hb 17 (by decide)
  have e20 : (decI c == (decI (pinW m 19) : NIdx)) = decide (c = pinW m 19) := hb 18 (by decide)
  have e21 : (decI c == (decI (pinW m 20) : NIdx)) = decide (c = pinW m 20) := hb 19 (by decide)
  have e22 : (decI c == (decI (pinW m 21) : NIdx)) = decide (c = pinW m 21) := hb 20 (by decide)
  have e23 : (decI c == (decI (pinW m 22) : NIdx)) = decide (c = pinW m 22) := hb 21 (by decide)
  have e24 : (decI c == (decI (pinW m 23) : NIdx)) = decide (c = pinW m 23) := hb 22 (by decide)
  have e25 : (decI c == (decI (pinW m 24) : NIdx)) = decide (c = pinW m 24) := hb 23 (by decide)
  have e26 : (decI c == (decI (pinW m 25) : NIdx)) = decide (c = pinW m 25) := hb 24 (by decide)
  have e27 : (decI c == (decI (pinW m 26) : NIdx)) = decide (c = pinW m 26) := hb 25 (by decide)
  have e28 : (decI c == (decI (pinW m 27) : NIdx)) = decide (c = pinW m 27) := hb 26 (by decide)
  have e29 : (decI c == (decI (pinW m 28) : NIdx)) = decide (c = pinW m 28) := hb 27 (by decide)
  simp only [e16, e17, e18, e19, e20, e21, e22, e23, e24, e25, e26, e27, e28, e29,
    decide_eq_true_eq, natBinOpOfSel,
    apply_ite (fun x : AM (Option NatBinOp) => StateT.run x a),
    apply_ite (fun o : Option NatBinOp => (Except.ok (o, a) : Except CheckError (Option NatBinOp × AState)))]
  rfl

/-- **`nat_bin_op_of_name`'s L-side triple**: memory unchanged, the result word is the code of
`natBinOpOfSel`, read inline off `PINS` (no callee). `hflag` is the pin table's filled flag
(`PinsR.full`'s own premise): a core function runs only once the driver has filled the pins. -/
theorem natBinOpOfNameL_spec (p : Prog) (hp : p.lookup "nat_bin_op_of_name" = some natBinOpOfNameL)
    (n : Nat) (s₀ : St) (_hflag : pinW s₀.mem 0 ≠ 0) (c : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "nat_bin_op_of_name" [c]
    ⦃fun r s' => s'.mem = s₀.mem ∧ LocEq s' s₀ ∧
      r.headD 0 = natBinOpOptW (natBinOpOfSel (pinW s₀.mem) c); ⊤⦄ := by
  rw [invoke_eq _ hp]
  simp only [callFn, natBinOpOfNameL]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, arena_grind] =>
      vcgen [evalE_tagE, evalE_idxAE, evalE_idxGE, exec, step, evalE, evalC, evalArgs, setLoc, setLocs, ld64] <;>
      finish [natBinOpOfSel, natBinOpOptW, natBinOpW, pinW_eq]

/-- An operation's code is a handle-sized word. -/
theorem natBinOpOptW_hw (o : Option NatBinOp) : HW (natBinOpOptW o) := by
  unfold HW
  rcases o with _ | o
  · decide
  · cases o <;> decide

/-- **`nat_bin_op_of_name` refines `natBinOpOfName?`**, through the word code (`decNatBinOp`). -/
@[refines ConRon.Arena.natBinOpOfName?]
theorem natBinOpOfName_refines (hp : WhnfDeltaProg p) (n : Nat) (s₀ : St) (a₀ : AState)
    (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv) (MM : ModeMaps) (eb c : Word)
    (hC : CoreS dn s₀.mem a₀ vis fe MM eb) (hc : HW c) (hflag : pinW s₀.mem 0 ≠ 0) :
    CoreSpec p n "nat_bin_op_of_name" [c] (natBinOpOfName? (decI c)) (fun r => decNatBinOp (r.headD 0))
      s₀ a₀ dn vis fe MM eb ResH := by
  have hrun := natBinOpOfName_run hC.pins.toPinsFull c hc
  apply CoreSpec.of_pure p n "nat_bin_op_of_name" [c] (natBinOpOfName? (decI c)) _ s₀ a₀ dn vis fe
    MM eb ResH hC
  · simp [AM.ok, hrun]
  · simp [AM.st, hrun]
  · apply M.triple_of_run
    intro s r s' hs hrun'
    obtain ⟨hmem, hloc, heq⟩ := L.M.of_run (P := fun s => s = s₀) hs hrun'
      (natBinOpOfNameL_spec p hp.natBinOpOfName n s₀ hflag c)
    subst hs
    refine ⟨hloc, hmem, ?_, ?_⟩
    · simp only [AM.res, hrun, heq, decNatBinOp_optW]
    · unfold ResH; rw [heq]; exact natBinOpOptW_hw _

/-- `reduce_nat(mode, vis, d, e)` refines `reduceNat` outside the loops (`hot = false`) at every knot fuel `F ≥ n`, given the knot's
`whnf` slot at L-fuel `n` (`KnotOK`). -/
def ReduceNatSpec (p : Prog) (n : Nat) : Prop :=
  ∀ (F : Nat) (s₀ : St) (a₀ : AState) (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv)
    (MM : ModeMaps) (eb mode d e : Word), n ≤ F → SlotPre s₀ a₀ dn vis fe MM eb mode → HW e →
    KnotUpTo p n →
    CoreSpec p n "reduce_nat" [mode, vis, d, e]
      (reduceNat (coreKnot (decMode mode) (decEager mode) fe id F) fe false d.toNat (decE e)) decOptR s₀ a₀ dn vis fe MM eb
      ResW

/-- `whnf_loop(mode, vis, d, e)` refines `whnfLoop` at every knot fuel `F ≥ n` and every loop fuel
`K ≥ n` (the lead's shape for the `2 ^ 62` loop fuels: `whnf_loop` refines `whnfLoop` directly,
generalized over the loop-fuel argument, so that `whnf`'s own theorem can instantiate it at
`K = whnfLoopFuel` under `n ≤ 2 ^ 62`). -/
def WhnfLoopSpec (p : Prog) (n : Nat) : Prop :=
  ∀ (F K : Nat) (s₀ : St) (a₀ : AState) (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv)
    (MM : ModeMaps) (eb mode d e : Word), n ≤ F → n ≤ K → SlotPre s₀ a₀ dn vis fe MM eb mode →
    HW e → KnotUpTo p n →
    CoreSpec p n "whnf_loop" [mode, vis, d, e]
      (whnfLoop (coreKnot (decMode mode) (decEager mode) fe id F) fe d.toNat K (decE e)) decH s₀ a₀ dn vis fe MM eb

/- `whnf_loop` refines `whnfLoop` and `whnf` refines the knot's `whnf` slot: proved in
`WhnfDeltaSlot.lean` (imports this file and `WhnfCoreSlot.lean`), exactly as `WhnfCoreSlot.lean`
proves `whnf_core`/`whnf_core_loop`. -/

end specs

end L.Arena
