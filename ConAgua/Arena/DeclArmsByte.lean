module

public import ConAgua.Arena.DeclArmsNat
import ConAgua.Census.Attr

@[expose] public section

/-!
# `checkDecl`'s definition arm in L, part 3: the certified byte array operations (lane `ronsync17`, helper `ronsync17-gates`)

lean4#16917 (con-leche tasks 656, 664): `ByteArray.size`, `ByteArray.getAsNat!` and `UInt8.ofNat`
are certified at their definition as the structural `Nat` operations are. Twin: con-ron's
`Core.lean` ("The certified byte array operations": `byteArrayOfList`, `byteListCons`,
`byteListNil`, `byteNat`, `byteOpEquations`, `byteOpTy`, `byteArraySupported`, `byteLitSupported`,
`byteOpGuard`, `byteOpReads`, `byteOpStoredOk`, `appOfConst`, `structTypeValued`, `fieldBodyOk`,
`byteFieldOk`, `bitVecFinOk`, `byteTowerOk`, `charTowerOk`, `charCode`, `byteOpTowerOk`) and
`DeclCheck.lean` (`checkByteOpAtFe2`, `byteOpEnvFail`, `checkByteOpEqs`, `checkByteOp`).

* The pinned names are `pin_at` reads at the twin's slots (`Pins.lean`): `Nat 1`, `Nat.zero 2`,
  `Nat.succ 3`, `List 7`, `List.nil 8`, `List.cons 9`, `Char 10`, `Nat.mod 22`, `ByteArray 54`,
  `ByteArray.mk 56`, `Array 57`, `Array.mk 58`, `UInt8 59`, `UInt8.ofNat 60`, `BitVec 61`,
  `Fin 62`, `UInt32 63`, `ByteArray.size 64`, `ByteArray.getAsNat! 65`.
* The recurrences are `natOpEquations`' list: an `IW` slice of pointers to `rec2` records
  `[lhs, rhs]`. `byte_eq_ctx(d)` interns the twin's `let` prefix into an 8-word `IW` record
  `[x, l, i, z, sN, baNil, baCons, baL]` (as the Rust's `ByteEqCtx`), the three arms are their own
  functions (the Rust's split).
* `FieldBody` (the twin's two lambdas as a datatype) is the pair `(kind, n)`: `kind 0` `appOf n`,
  `kind 1` `isConst n`.
* A `*TyOk (fe.find? n)` call is `env_find(n, vis)` then the gate on its `(found, record)`, as
  `nat_lit_supported`'s.
-/

namespace L.Ind

open L.Arena

/-! ## The constructor forms -/

/-- `byte_array_of_list(l)`: `ByteArray.mk (Array.mk.{0} UInt8 l)`. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1624-1636 ConRon.Arena.byteArrayOfList
@[no_expose, l_impl ConRon.Arena.byteArrayOfList]
def byteArrayOfListL : FunDecl := lfn (l) locals (amn, amc, un, uc, am, arr, bmn, bmc, r) {
  amn := call pin_at(55);
  amc := call const_e_zero(amn);
  un := call pin_at(56);
  uc := call const_e(un);
  am := call mk_app(amc, uc);
  arr := call mk_app(am, l);
  bmn := call pin_at(53);
  bmc := call const_e(bmn);
  r := call mk_app(bmc, arr);
  return r
}

/-- `byte_list_cons(x, l)`: `List.cons.{0} UInt8 x l`. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1638-1647 ConRon.Arena.byteListCons
@[no_expose, l_impl ConRon.Arena.byteListCons]
def byteListConsL : FunDecl := lfn (x, l) locals (lcn, lcc, un, uc, f1, f2, r) {
  lcn := call pin_at(9);
  lcc := call const_e_zero(lcn);
  un := call pin_at(56);
  uc := call const_e(un);
  f1 := call mk_app(lcc, uc);
  f2 := call mk_app(f1, x);
  r := call mk_app(f2, l);
  return r
}

/-- `byte_list_nil()`: `List.nil.{0} UInt8`. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1649-1656 ConRon.Arena.byteListNil
@[no_expose, l_impl ConRon.Arena.byteListNil]
def byteListNilL : FunDecl := lfn () locals (lnn, lnc, un, uc, r) {
  lnn := call pin_at(8);
  lnc := call const_e_zero(lnn);
  un := call pin_at(56);
  uc := call const_e(un);
  r := call mk_app(lnc, uc);
  return r
}

/-- `byte_nat(x)`: a byte's number, `x.toBitVec.toFin.val`, as three projections (field 0 of
`UInt8`, of `BitVec`, of `Fin`). -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1658-1667 ConRon.Arena.byteNat
@[no_expose, l_impl ConRon.Arena.byteNat]
def byteNatL : FunDecl := lfn (x) locals (un, p1, bv, p2, fi, r) {
  un := call pin_at(56);
  p1 := call mk_proj(un, 0, x);
  bv := call pin_at(58);
  p2 := call mk_proj(bv, 0, p1);
  fi := call pin_at(59);
  r := call mk_proj(fi, 0, p2);
  return r
}

/-! ## The recurrences -/

/-- `byte_eq_ctx_rest(q)`: the second half of `byteOpEquations`' `let` prefix (`Nat.zero`,
`Nat.succ`'s name, the three byte array constructor forms over `x := IW[q]`, `l := IW[q + 1]`),
into `IW[q + 3 ‥ q + 7]`. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1669-1719 ConRon.Arena.byteOpEquations
@[no_expose] def byteEqCtxRest : FunDecl :=
    lfn (q) locals (zn, z, sN, nilE, baNil, consE, baCons, baL) {
  zn := call pin_at(2);
  z := call const_e(zn);
  sN := call pin_at(3);
  nilE := call byte_list_nil();
  baNil := call byte_array_of_list(nilE);
  consE := call byte_list_cons(IW.u64[q], IW.u64[q + 1]);
  baCons := call byte_array_of_list(consE);
  baL := call byte_array_of_list(IW.u64[q + 1]);
  IW.u64[q + 3] := z; IW.u64[q + 4] := sN; IW.u64[q + 5] := baNil; IW.u64[q + 6] := baCons;
  IW.u64[q + 7] := baL;
  return 0
}

/-- `byte_eq_ctx(d)`: `byteOpEquations`' `let` prefix, in its order, as the 8-word `IW` record
`[x, l, i, z, sN, baNil, baCons, baL]`: `x := fvar d : UInt8`, `l := fvar (d + 1) : List.{0}
UInt8`, `i := fvar (d + 2) : Nat`, then `byte_eq_ctx_rest`. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1669-1719 ConRon.Arena.byteOpEquations
@[no_expose] def byteEqCtx : FunDecl := lfn (d) locals (un, uc, x, ln, lc, lty, l, nn, nt, i, q, u) {
  un := call pin_at(56);
  uc := call const_e(un);
  x := call intern_fvar(d, uc);
  ln := call pin_at(7);
  lc := call const_e_zero(ln);
  lty := call mk_app(lc, uc);
  l := call intern_fvar(d + 1, lty);
  nn := call pin_at(1);
  nt := call const_e(nn);
  i := call intern_fvar(d + 2, nt);
  q := call iw_alloc(8);
  IW.u64[q] := x; IW.u64[q + 1] := l; IW.u64[q + 2] := i;
  u := call byte_eq_ctx_rest(q);
  return q
}

/-- `byte_eqs_size(c, cx)`: `ByteArray.size`'s recurrences, `c ⟨⟨[]⟩⟩ = 0` and
`c ⟨⟨x :: l⟩⟩ = succ (c ⟨⟨l⟩⟩)`. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1669-1719 ConRon.Arena.byteOpEquations
@[no_expose] def byteEqsSize : FunDecl := lfn (c, cx) locals (l1, l2, inner, r2, q, u) {
  l1 := call nat_ap1(c, IW.u64[cx + 5]);
  l2 := call nat_ap1(c, IW.u64[cx + 6]);
  inner := call nat_ap1(c, IW.u64[cx + 7]);
  r2 := call nat_ap1(IW.u64[cx + 4], inner);
  (q, u) := call nat_eq_list2(l1, IW.u64[cx + 3], l2, r2);
  return (q, 2)
}

/-- `byte_eqs_get(c, cx)`: `ByteArray.getAsNat!`'s recurrences, `c ⟨⟨[]⟩⟩ i = 0`,
`c ⟨⟨x :: l⟩⟩ (succ i) = c ⟨⟨l⟩⟩ i`, `c ⟨⟨x :: l⟩⟩ 0 = byteNat x`. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1669-1719 ConRon.Arena.byteOpEquations
@[no_expose] def byteEqsGet : FunDecl := lfn (c, cx) locals (l1, si, l2, r2, l3, r3, q, u) {
  l1 := call nat_ap2(c, IW.u64[cx + 5], IW.u64[cx + 2]);
  si := call nat_ap1(IW.u64[cx + 4], IW.u64[cx + 2]);
  l2 := call nat_ap2(c, IW.u64[cx + 6], si);
  r2 := call nat_ap2(c, IW.u64[cx + 7], IW.u64[cx + 2]);
  l3 := call nat_ap2(c, IW.u64[cx + 6], IW.u64[cx + 3]);
  r3 := call byte_nat(IW.u64[cx]);
  (q, u) := call nat_eq_list3(l1, IW.u64[cx + 3], l2, r2, l3, r3);
  return (q, 3)
}

/-- `byte_eqs_of_nat(c, cx)`: `UInt8.ofNat`'s recurrence, `byteNat (c i) = Nat.mod i 256`. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1669-1719 ConRon.Arena.byteOpEquations
@[no_expose] def byteEqsOfNat : FunDecl := lfn (c, cx) locals (oi, l1, k, mo, r1, p, q, u) {
  oi := call nat_ap1(c, IW.u64[cx + 2]);
  l1 := call byte_nat(oi);
  k := call rom_lit(256);
  mo := call pin_at(21);
  r1 := call nat_ap2(mo, IW.u64[cx + 2], k);
  p := call rec2(l1, r1);
  (q, u) := call sl_new1(p);
  return (q, 1)
}

/-- `byte_op_equations(d, c)`: `byteOpEquations d c`, the recurrences of a certified byte array
operation over `x := fvar d : UInt8`, `l := fvar (d + 1)`, `i := fvar (d + 2)`; the empty list
for any other name. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1669-1719 ConRon.Arena.byteOpEquations
@[no_expose, l_impl ConRon.Arena.byteOpEquations]
def byteOpEquationsL : FunDecl := lfn (d, c) locals (cx, sz, gt, on, q, l) {
  cx := call byte_eq_ctx(d);
  sz := call pin_at(61);
  gt := call pin_at(62);
  on := call pin_at(57);
  if c == sz { (q, l) := call byte_eqs_size(c, cx); return (q, l) };
  if c == gt { (q, l) := call byte_eqs_get(c, cx); return (q, l) };
  if c == on { (q, l) := call byte_eqs_of_nat(c, cx); return (q, l) };
  return (0, 0)
}

/-! ## The guards -/

/-- `byte_op_ty(c)`: the pinned type, `ByteArray → Nat` (`size`), `ByteArray → Nat → Nat`
(`getAsNat!`), `Nat → UInt8` (anything else, `UInt8.ofNat`). -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1721-1736 ConRon.Arena.byteOpTy
@[no_expose, l_impl ConRon.Arena.byteOpTy]
def byteOpTyL : FunDecl := lfn (c) locals (sz, gt, ba, nt, bc, nn, un, r) {
  sz := call pin_at(61);
  gt := call pin_at(62);
  ba := call pin_at(51);
  nt := call pin_at(1);
  if c == sz { r := call arrow_consts(ba, nt); return r };
  if c == gt {
    bc := call const_e(ba);
    nn := call arrow_consts(nt, nt);
    r := call mk_forall(bc, nn);
    return r
  };
  un := call pin_at(56);
  r := call arrow_consts(nt, un);
  return r
}

/-- `byte_array_supported_rest(vis)`: `byteArraySupported`'s last four tests (`UInt8`, `List`,
`List.nil`, `List.cons`), the cited chain's tail (the Rust's `byte_array_supported_rest`). -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1738-1761 ConRon.Arena.byteArraySupported
@[no_expose] def byteArraySupportedRest : FunDecl := lfn (vis) locals (n, f, q, ok) {
  n := call pin_at(56);
  (f, q) := call env_find(n, vis);
  ok := call uint8_ty_ok(f, q);
  if ok == 0 { return 0 };
  n := call pin_at(7);
  (f, q) := call env_find(n, vis);
  ok := call list_ty_ok(f, q);
  if ok == 0 { return 0 };
  n := call pin_at(8);
  (f, q) := call env_find(n, vis);
  ok := call list_nil_ty_ok(f, q);
  if ok == 0 { return 0 };
  n := call pin_at(9);
  (f, q) := call env_find(n, vis);
  ok := call list_cons_ty_ok(f, q);
  return ok
}

/-- `byte_array_supported(vis)`: the `Nat` literal's support, then `ByteArray`, `ByteArray.mk`,
`Array`, `Array.mk` at their pinned shapes, then `byte_array_supported_rest`; the cited `&&`
chain, short-circuiting. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1738-1761 ConRon.Arena.byteArraySupported
@[no_expose, l_impl ConRon.Arena.byteArraySupported]
def byteArraySupportedL : FunDecl := lfn (vis) locals (ok, n, f, q) {
  ok := call nat_lit_supported(vis);
  if ok == 0 { return 0 };
  n := call pin_at(51);
  (f, q) := call env_find(n, vis);
  ok := call byte_array_ty_ok(f, q);
  if ok == 0 { return 0 };
  n := call pin_at(53);
  (f, q) := call env_find(n, vis);
  ok := call byte_array_mk_ty_ok(f, q);
  if ok == 0 { return 0 };
  n := call pin_at(54);
  (f, q) := call env_find(n, vis);
  ok := call array_ty_ok(f, q);
  if ok == 0 { return 0 };
  n := call pin_at(55);
  (f, q) := call env_find(n, vis);
  ok := call array_mk_ty_ok(f, q);
  if ok == 0 { return 0 };
  ok := call byte_array_supported_rest(vis);
  return ok
}

/-- `byte_lit_supported(vis)`: `byte_array_supported`, then `UInt8.ofNat` at its pinned type. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1763-1775 ConRon.Arena.byteLitSupported
@[no_expose, l_impl ConRon.Arena.byteLitSupported]
def byteLitSupportedL : FunDecl := lfn (vis) locals (ok, n, f, q) {
  ok := call byte_array_supported(vis);
  if ok == 0 { return 0 };
  n := call pin_at(57);
  (f, q) := call env_find(n, vis);
  ok := call uint8_of_nat_ty_ok(f, q);
  return ok
}

/-- `byte_op_guard_of_nat(vis)`: `byteOpGuard`'s `UInt8.ofNat` arm: the `Nat` literal's support,
`UInt8` at its pinned shape, `BitVec`, `Fin` and `Nat.mod` stored (`UInt8`'s gate runs before the
three lookups, as the twin's `let u ← …`). -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1777-1797 ConRon.Arena.byteOpGuard
@[no_expose] def byteOpGuardOfNat : FunDecl := lfn (vis) locals (ok, n, f, q, u) {
  ok := call nat_lit_supported(vis);
  if ok == 0 { return 0 };
  n := call pin_at(56);
  (f, q) := call env_find(n, vis);
  u := call uint8_ty_ok(f, q);
  if u == 0 { return 0 };
  n := call pin_at(58);
  (f, q) := call env_find(n, vis);
  if f == 0 { return 0 };
  n := call pin_at(59);
  (f, q) := call env_find(n, vis);
  if f == 0 { return 0 };
  n := call pin_at(21);
  (f, q) := call env_find(n, vis);
  return u64(f != 0)
}

/-- `byte_op_guard(vis, c)`: **a certified byte array operation's install guard**, read after it is
stored: `byte_array_supported` for `ByteArray.size`; that, `BitVec` and `Fin` stored for
`ByteArray.getAsNat!`; `byte_op_guard_of_nat` for `UInt8.ofNat`. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1777-1797 ConRon.Arena.byteOpGuard
@[no_expose, l_impl ConRon.Arena.byteOpGuard]
def byteOpGuardL : FunDecl := lfn (vis, c) locals (sz, gt, b, n, f, q) {
  sz := call pin_at(61);
  gt := call pin_at(62);
  if c == sz { b := call byte_array_supported(vis); return b };
  if c == gt {
    b := call byte_array_supported(vis);
    if b == 0 { return 0 };
    n := call pin_at(58);
    (f, q) := call env_find(n, vis);
    if f == 0 { return 0 };
    n := call pin_at(59);
    (f, q) := call env_find(n, vis);
    return u64(f != 0)
  };
  b := call byte_op_guard_of_nat(vis);
  return b
}

/-- `byte_op_reads(c)`: the names `byte_op_guard` reads, pushed (`needs_name`) in the twin's
order: the `Nat` literal's three, then for `ByteArray.size`/`getAsNat!` the array operations'
eight (`ByteArray`, `ByteArray.mk`, `Array`, `Array.mk`, `UInt8`, `List`, `List.nil`,
`List.cons`) and for `getAsNat!` `BitVec`, `Fin`; for `UInt8.ofNat` `UInt8`, `BitVec`, `Fin`,
`Nat.mod`. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1799-1827 ConRon.Arena.byteOpReads
@[no_expose, l_impl ConRon.Arena.byteOpReads]
-- Shape note: the twin returns the list for `pinFootprintLits` to append; L pushes each name
-- (`needs_name`), as the other footprint functions do.
def byteOpReadsL : FunDecl := lfn (c) locals (sz, gt, n, u) {
  sz := call pin_at(61);
  gt := call pin_at(62);
  n := call pin_at(1); u := call needs_name(n);
  n := call pin_at(2); u := call needs_name(n);
  n := call pin_at(3); u := call needs_name(n);
  if c == sz || c == gt {
    n := call pin_at(51); u := call needs_name(n);
    n := call pin_at(53); u := call needs_name(n);
    n := call pin_at(54); u := call needs_name(n);
    n := call pin_at(55); u := call needs_name(n);
    n := call pin_at(56); u := call needs_name(n);
    n := call pin_at(7); u := call needs_name(n);
    n := call pin_at(8); u := call needs_name(n);
    n := call pin_at(9); u := call needs_name(n);
    if c == gt {
      n := call pin_at(58); u := call needs_name(n);
      n := call pin_at(59); u := call needs_name(n)
    };
    return 0
  };
  n := call pin_at(56); u := call needs_name(n);
  n := call pin_at(58); u := call needs_name(n);
  n := call pin_at(59); u := call needs_name(n);
  n := call pin_at(21); u := call needs_name(n);
  return 0
}

/-- `byte_op_stored_ok(vis, n)`: the operation `n` stored as a level-free definition of its
pinned type (`byte_op_ty`, interned first, as the twin's). -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1829-1836 ConRon.Arena.byteOpStoredOk
@[no_expose, l_impl ConRon.Arena.byteOpStoredOk]
def byteOpStoredOkL : FunDecl := lfn (vis, n) locals (t, f, q, r) {
  t := call byte_op_ty(n);
  (f, q) := call env_find(n, vis);
  r := call defn_lp_free_ty_is(f, q, t);
  return r
}

/-! ## The projection towers -/

/-- `app_of_const(n, e)`: `e` is an application of the level-free constant `n`. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1838-1853 ConRon.Arena.appOfConst
@[no_expose, l_impl ConRon.Arena.appOfConst]
def appOfConstL : FunDecl := lfn (n, e) locals (t, i, f, el) {
  if ⟦e⟧.tag != 4 { return 0 };
  (t, i) := node APP⟦e⟧;
  f := APP⟨t, i⟩.f;
  if ⟦f⟧.tag != 3 { return 0 };
  (t, i) := node CONST⟦f⟧;
  el := call pin_word(52);
  return u64(CONST⟨t, i⟩.us == el) & u64(CONST⟨t, i⟩.n == n)
}

/-- `struct_type_valued(vis, t)`: the stored structure `t` (an inductive type, kind `3`) is a
type: its stored type ends in a sort that is not zero at every valuation. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1855-1867 ConRon.Arena.structTypeValued
@[no_expose, l_impl ConRon.Arena.structTypeValued]
def structTypeValuedL : FunDecl := lfn (vis, t) locals (f, q, g, s, z) {
  (f, q) := call env_find(t, vis);
  if f == 0 { return 0 };
  if EREC⦃q⦄ != 3 { return 0 };
  (g, s) := call former_res_sort(EREC⦃q + ⟪CI.cv + CV.type⟫⦄);
  if g == 0 { return 0 };
  z := call lv_always_zero(s);
  return u64(z == 0)
}

/-- `field_body_ok(kind, n, e)`: the `FieldBody` `(kind, n)` applied to the field's type `e`:
`appOfConst n e` (`kind 0`), `e == .const n []` (`kind 1`, the constant interned as the twin's). -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1879-1887 ConRon.Arena.fieldBodyOk
@[no_expose, l_impl ConRon.Arena.fieldBodyOk]
def fieldBodyOkL : FunDecl := lfn (kind, n, e) locals (r, c) {
  if kind == 0 { r := call app_of_const(n, e); return r };
  c := call const_e(n);
  return u64(e == c)
}

/-- `byte_field_ok(vis, t, np, kind, n)`: field 0 of the structure `t`: a level-free table of `np`
parameters, the field's type (the entry's body, `0` past the bodies as `getD`'s default) passing
the `FieldBody` `(kind, n)`, and `t` type-valued. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1889-1899 ConRon.Arena.byteFieldOk
@[no_expose, l_impl ConRon.Arena.byteFieldOk]
def byteFieldOkL : FunDecl := lfn (vis, t, np, kind, n) locals (f, q, body, b, r) {
  (f, q) := call find_proj(vis, t, 0);
  if f == 0 { return 0 };
  if EREC⦃q + ⟪ProjTbl.numParams⟫⦄ != np { return 0 };
  if EREC⦃q + ⟪ProjTbl.lpsLen⟫⦄ != 0 { return 0 };
  body := 0;
  if 0 < EREC⦃q + ⟪ProjTbl.bodiesLen⟫⦄ { body := EREC⦃EREC⦃q + ⟪ProjTbl.bodiesOff⟫⦄⦄ };
  b := call field_body_ok(kind, n, body);
  if b == 0 { return 0 };
  r := call struct_type_valued(vis, t);
  return r
}

/-- `bit_vec_fin_ok(vis)`: the towers' last two steps: field 0 of `BitVec` (one parameter) a
`Fin`, field 0 of `Fin` (one parameter) the type `Nat`. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1901-1911 ConRon.Arena.bitVecFinOk
@[no_expose, l_impl ConRon.Arena.bitVecFinOk]
def bitVecFinOkL : FunDecl := lfn (vis) locals (bv, fi, b, nt, r) {
  bv := call pin_at(58);
  fi := call pin_at(59);
  b := call byte_field_ok(vis, bv, 1, 0, fi);
  if b == 0 { return 0 };
  nt := call pin_at(1);
  r := call byte_field_ok(vis, fi, 1, 1, nt);
  return r
}

/-- `byte_tower_ok(vis)`: the projections `byte_nat` reads: field 0 of `UInt8` a `BitVec`, then
`bit_vec_fin_ok`. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1913-1920 ConRon.Arena.byteTowerOk
@[no_expose, l_impl ConRon.Arena.byteTowerOk]
def byteTowerOkL : FunDecl := lfn (vis) locals (un, bv, b, r) {
  un := call pin_at(56);
  bv := call pin_at(58);
  b := call byte_field_ok(vis, un, 0, 0, bv);
  if b == 0 { return 0 };
  r := call bit_vec_fin_ok(vis);
  return r
}

/-- `char_tower_ok(vis)`: the projections a character's code point is read through: field 0 of
`Char` the type `UInt32`, field 0 of `UInt32` a `BitVec`, then `bit_vec_fin_ok`. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1922-1932 ConRon.Arena.charTowerOk
@[no_expose, l_impl ConRon.Arena.charTowerOk]
def charTowerOkL : FunDecl := lfn (vis) locals (ch, u32, b, bv, r) {
  ch := call pin_at(10);
  u32 := call pin_at(60);
  b := call byte_field_ok(vis, ch, 0, 1, u32);
  if b == 0 { return 0 };
  bv := call pin_at(58);
  b := call byte_field_ok(vis, u32, 0, 0, bv);
  if b == 0 { return 0 };
  r := call bit_vec_fin_ok(vis);
  return r
}

/-- `char_code(c)`: a character's code point, `c.val.toBitVec.toFin.val`, as four projections. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1934-1944 ConRon.Arena.charCode
@[no_expose, l_impl ConRon.Arena.charCode]
def charCodeL : FunDecl := lfn (c) locals (ch, p1, u32, p2, bv, p3, fi, r) {
  ch := call pin_at(10);
  p1 := call mk_proj(ch, 0, c);
  u32 := call pin_at(60);
  p2 := call mk_proj(u32, 0, p1);
  bv := call pin_at(58);
  p3 := call mk_proj(bv, 0, p2);
  fi := call pin_at(59);
  r := call mk_proj(fi, 0, p3);
  return r
}

/-- `byte_op_tower_ok(vis, c)`: the projections an operation's recurrences read: none for
`ByteArray.size`, else `byte_tower_ok`. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1946-1951 ConRon.Arena.byteOpTowerOk
@[no_expose, l_impl ConRon.Arena.byteOpTowerOk]
def byteOpTowerOkL : FunDecl := lfn (vis, c) locals (sz, r) {
  sz := call pin_at(61);
  if c == sz { return 1 };
  r := call byte_tower_ok(vis);
  return r
}

/-! ## The gate -/

/-- `check_byte_op_at_fe2(vis2, c)`: the reads at the extended view: `byte_op_guard` and
`byte_op_stored_ok`, then the stored definition's value: `(1, value)`, or `(0, 0)` where a guard
failed (the decline). A stored definition is what `byte_op_stored_ok` passed; anything else is
the twin's internal error. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1546-1558 ConRon.Arena.checkByteOpAtFe2
@[no_expose, l_impl ConRon.Arena.checkByteOpAtFe2]
def checkByteOpAtFe2L : FunDecl := lfn (vis2, c) locals (g, f, r) {
  g := call byte_op_guard(vis2, c);
  if g == 0 { return (0, 0) };
  g := call byte_op_stored_ok(vis2, c);
  if g == 0 { return (0, 0) };
  (f, r) := call env_find(c, vis2);
  if f == 0 { abort };
  if EREC⦃r⦄ != 1 { abort };
  return (1, EREC⦃r + ⟪CI.defnValue⟫⦄)
}

/-- `byte_op_env_fail(c)`: the decline of a byte array operation's environment, naming the
operation. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1560-1571 ConRon.Arena.byteOpEnvFail
@[no_expose, l_impl ConRon.Arena.byteOpEnvFail]
def byteOpEnvFailL : FunDecl := lfn (c) locals (sz, gt) {
  sz := call pin_at(61);
  gt := call pin_at(62);
  if c == sz { fail R_NONSTANDARD_BYTE_ARRAY_OPERATION_ENVIRONMENT_BYTEARRAY };
  if c == gt { fail R_NONSTANDARD_BYTE_ARRAY_OPERATION_ENVIRONMENT };
  fail R_NONSTANDARD_BYTE_ARRAY_OPERATION_ENVIRONMENT_UINT8
}

/-- `check_byte_op_eqs(vis, c, v2)`: the recurrences (`byte_op_equations 0 c`), `c` replaced by
the stored value `v2`, certified at `vis` at depth 3 (`certify_eqs`); a failure is the decline
naming the operation. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1573-1590 ConRon.Arena.checkByteOpEqs
@[no_expose, l_impl ConRon.Arena.checkByteOpEqs]
def checkByteOpEqsL : FunDecl := lfn (vis, c, v2) locals (eo, el, so, sl, ok, sz, gt) {
  (eo, el) := call byte_op_equations(0, c);
  (so, sl) := call subst_const0_pairs(c, v2, eo, el);
  ok := call certify_eqs(vis, 3, so, sl);
  if ok != 0 { return 0 };
  sz := call pin_at(61);
  gt := call pin_at(62);
  if c == sz { fail R_NONSTANDARD_BYTE_ARRAY_OPERATION };
  if c == gt { fail R_NONSTANDARD_BYTE_ARRAY };
  fail R_NONSTANDARD_BYTE_ARRAY_OPERATION_UINT8
}

/-- `check_byte_op(vis, p, c)`: **a certified byte array operation's install check**: the record
`p` pushed for the reads at the extended view (`check_byte_op_at_fe2`) and popped (the own layer's
row of `c` put back, `env_pop_temp`, the literal flags set back, `env_set_flags`), then at `vis`
the tower (`byte_op_tower_ok`) and the recurrences (`check_byte_op_eqs`); returns the view. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1592-1618 ConRon.Arena.checkByteOp
@[no_expose, l_impl ConRon.Arena.checkByteOp]
def checkByteOpL : FunDecl := lfn (vis, p, c) locals (rc, rq, fn, fs, w, f, v, v2, z, b) {
  (rc, rq) := call env_row_get(c);
  fn := CTL.u64[160];
  fs := CTL.u64[161];
  w := call env_push(vis, p);
  (f, v) := call check_byte_op_at_fe2(w, c);
  v2 := call env_pop_temp(w, c, rc, rq);
  z := call env_set_flags(fn, fs);
  if f == 0 { z := call byte_op_env_fail(c) };
  b := call byte_op_tower_ok(v2, c);
  if b == 0 { z := call byte_op_env_fail(c) };
  z := call check_byte_op_eqs(v2, c, v);
  return v2
}

/-! ## The module's program -/

/-- This module's functions. -/
def declArmsByteFns : Prog :=
  [("byte_array_of_list", byteArrayOfListL), ("byte_list_cons", byteListConsL),
   ("byte_list_nil", byteListNilL), ("byte_nat", byteNatL), ("byte_eq_ctx_rest", byteEqCtxRest),
   ("byte_eq_ctx", byteEqCtx), ("byte_eqs_size", byteEqsSize), ("byte_eqs_get", byteEqsGet),
   ("byte_eqs_of_nat", byteEqsOfNat), ("byte_op_equations", byteOpEquationsL),
   ("byte_op_ty", byteOpTyL), ("byte_array_supported_rest", byteArraySupportedRest),
   ("byte_array_supported", byteArraySupportedL), ("byte_lit_supported", byteLitSupportedL),
   ("byte_op_guard_of_nat", byteOpGuardOfNat), ("byte_op_guard", byteOpGuardL),
   ("byte_op_reads", byteOpReadsL), ("byte_op_stored_ok", byteOpStoredOkL),
   ("app_of_const", appOfConstL), ("struct_type_valued", structTypeValuedL),
   ("field_body_ok", fieldBodyOkL), ("byte_field_ok", byteFieldOkL),
   ("bit_vec_fin_ok", bitVecFinOkL), ("byte_tower_ok", byteTowerOkL),
   ("char_tower_ok", charTowerOkL), ("char_code", charCodeL),
   ("byte_op_tower_ok", byteOpTowerOkL), ("check_byte_op_at_fe2", checkByteOpAtFe2L),
   ("byte_op_env_fail", byteOpEnvFailL), ("check_byte_op_eqs", checkByteOpEqsL),
   ("check_byte_op", checkByteOpL)]

end L.Ind
