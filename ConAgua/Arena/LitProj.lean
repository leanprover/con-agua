module

public import ConAgua.Arena.Tiers
import ConAgua.Census.Attr

@[expose] public section

/-!
# Literal projections and the old string-literal rule in L (lane `ronsync17`, helper `ronsync17-core`)

Twin: con-ron's `proof/ConRon/Arena/Core.lean` ("The old string-literal rule", "Byte array
literals"; lean4#16917, con-leche tasks 662, 663). L names and their twins:

| L | twin | notes |
|---|---|---|
| `byte_lit_stored(vis)` | `IFEnv.byteLitStoredBy` | `lits_stored` over `0‥3`, then `3‥12` |
| `proj_table_ok(vis, t, i, ctor, np, nf)` | `projTableOk` | `find_proj`'s record, its four words |
| `str_table_ok(vis)`, `byte_table_ok(vis)` | `strTableOk`, `byteTableOk` | `proj_table_ok` at the pins |
| `const_e_zero(n)` | `constEZero` | `intern_const(n, [zero])`, the list by `str_ls1` |
| `byte_lit_cons_spine(cons, ofNat, nilE, k, n)` | `byteLitConsSpine` | the pool words `[k, n)`, one byte each |
| `byte_lit_data(h)` | `byteLitData` | the literal's record gives the byte slice (as `str_lit_ctor`) |
| `lit_proj(vis, sn, i, c)` | `litProj?` | `(0, 0)` none, `(1, x)`; a string literal's byte array literal is interned on the string node's own slice (`intern_lit_bytes`, no copy) |
| `defn_lp_free_ty_is(found, p, t)` | `defnLpFreeTyIs` | `(found, p)` is `find?`'s result |
| `arrow_consts(a, b)`, `list_char_ty()` | `arrowConsts`, `listCharTy` | interned in the twin's order |
| `char_of_nat_ok(found, p)`, `string_of_list_ok(found, p)` | `charOfNatOk`, `stringOfListOk` | the type interned whether or not the name is stored, as the twin's |
| `of_list_on(vis)` | `ofListOn` | the cited `&&` chain, short-circuiting |
| `str_of_list_expand(vis, a, b)` | `strOfListExpand` | `(0, 0)` none, `(1, x)` |

Every view is the twin's: a tag test, then the node (`node` aborts on a dangling handle, where the
twin fails).
-/

namespace L.Arena

/-- `byte_lit_stored(vis)`: are the twelve names a byte array literal reads stored in the view
`vis` (the `Nat` trio, then the nine of the byte array literal). -/
-- con-ron: ConRon/Arena/Env.lean:330-335 ConRon.Arena.IFEnv.byteLitStoredBy
@[no_expose, l_impl ConRon.Arena.IFEnv.byteLitStoredBy]
def byteLitStoredL : FunDecl := lfn (vis) locals (a, b) {
  a := call lits_stored(vis, 0, 3);
  if a == 0 { return 0 };
  b := call lits_stored(vis, 3, 12);
  return b
}

/-- `proj_table_ok(vis, t, i, ctor, np, nf)`: the projection table of `t` at field `i` names `ctor`
as the level-free constructor of `np` parameters and `nf` fields. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:819-831 ConRon.Arena.projTableOk
@[no_expose, l_impl ConRon.Arena.projTableOk]
def projTableOkL : FunDecl := lfn (vis, t, i, ctor, np, nf) locals (f, q) {
  (f, q) := call find_proj(vis, t, i);
  if f == 0 { return 0 };
  if EREC⦃q + ⟪ProjTbl.ctor⟫⦄ != ctor { return 0 };
  if EREC⦃q + ⟪ProjTbl.numParams⟫⦄ != np { return 0 };
  if EREC⦃q + ⟪ProjTbl.numFields⟫⦄ != nf { return 0 };
  return u64(EREC⦃q + ⟪ProjTbl.lpsLen⟫⦄ == 0)
}

/-- `str_table_ok(vis)`: `String`'s field 1 names `String.ofByteArray` (no parameters, two
fields). -/
-- con-ron: ConRon/Arena/CoreDefs.lean:833-841 ConRon.Arena.strTableOk
@[no_expose, l_impl ConRon.Arena.strTableOk]
def strTableOkL : FunDecl := lfn (vis) locals (sn, ob, r) {
  sn := call pin_at(5);
  ob := call pin_at(49);
  r := call proj_table_ok(vis, sn, 1, ob, 0, 2);
  return r
}

/-- `byte_table_ok(vis)`: `ByteArray`'s field 0 names `ByteArray.mk` (no parameters, one
field). -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1037-1045 ConRon.Arena.byteTableOk
@[no_expose, l_impl ConRon.Arena.byteTableOk]
def byteTableOkL : FunDecl := lfn (vis) locals (ba, mk, r) {
  ba := call pin_at(51);
  mk := call pin_at(53);
  r := call proj_table_ok(vis, ba, 0, mk, 0, 1);
  return r
}

/-- `const_e_zero(n)`: `.const n [.zero]`, interned. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:782-790 ConRon.Arena.constEZero
@[no_expose, l_impl ConRon.Arena.constEZero]
def constEZeroL : FunDecl := lfn (n) locals (z, zs, r) {
  z := call pin_word(53);
  zs := call str_ls1(z);
  r := call intern_const(n, zs);
  return r
}

/-- `byte_lit_cons_spine(cons, ofNat, nilE, k, n)`: the `List.cons` spine of the bytes at the pool
words `[k, n)`; the rest of the spine first, then the byte's nodes, as the twin's recursion
interns them. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1002-1013 ConRon.Arena.byteLitConsSpine
@[no_expose, l_impl ConRon.Arena.byteLitConsSpine]
def byteLitConsSpineL : FunDecl := lfn (cons, ofNat, nilE, k, n) locals (rest, lit, b, f, r) {
  if n <= k { return nilE };
  rest := call byte_lit_cons_spine(cons, ofNat, nilE, k + 1, n);
  lit := call rom_lit(POOL⦃k⦄);
  b := call mk_app(ofNat, lit);
  f := call mk_app(cons, b);
  r := call mk_app(f, rest);
  return r
}

/-- `byte_lit_data(h)`: the field `Array.mk.{0} UInt8 (List.cons.{0} UInt8 (UInt8.ofNat b₁) …
(List.nil.{0} UInt8))` of the byte array literal `h`: the prefix, then the literal's record (read
after the prefix, so at the memory the spine reads) gives the bytes' pool slice, then the
`Array.mk` head. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1015-1035 ConRon.Arena.byteLitData
@[no_expose, l_impl ConRon.Arena.byteLitData]
def byteLitDataL : FunDecl :=
  lfn (h) locals (un, uc, ln, lnc, nilE, lcn, lcc, cons, on, ofNat, t, i, o, cnt, spine, amn, amc,
    am, r) {
  un := call pin_at(56);
  uc := call const_e(un);
  ln := call pin_at(8);
  lnc := call const_e_zero(ln);
  nilE := call mk_app(lnc, uc);
  lcn := call pin_at(9);
  lcc := call const_e_zero(lcn);
  cons := call mk_app(lcc, uc);
  on := call pin_at(57);
  ofNat := call const_e(on);
  if ⟦h⟧.tag != 8 { abort };
  (t, i) := node LIT⟦h⟧;
  if LIT⟨t, i⟩.kind != 2 { abort };
  o := LIT⟨t, i⟩.o;
  cnt := LIT⟨t, i⟩.l;
  spine := call byte_lit_cons_spine(cons, ofNat, nilE, o, o + cnt);
  amn := call pin_at(55);
  amc := call const_e_zero(amn);
  am := call mk_app(amc, uc);
  r := call mk_app(am, spine);
  return r
}

/-- `lit_proj(vis, sn, i, c)`: the projection of the literal `c` at field `i` of `sn`. Field `0` of
`String` at a string literal is its UTF-8 byte array literal: **interned on the string node's own
pool slice** (`intern_lit_bytes` of its record's offset and length, no copy: a string literal's
slice holds its UTF-8 bytes, one per word). Field `0` of `ByteArray` at a byte array literal is
`byte_lit_data`. Each behind the literal's flag and its structure's table. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:1047-1076 ConRon.Arena.litProj?
@[no_expose, l_impl ConRon.Arena.litProj?]
def litProjL : FunDecl := lfn (vis, sn, i, c) locals (t, x, k, o, l, pn, ok, r) {
  if ⟦c⟧.tag != 8 { return (0, 0) };
  (t, x) := node LIT⟦c⟧;
  k := LIT⟨t, x⟩.kind;
  o := LIT⟨t, x⟩.o;
  l := LIT⟨t, x⟩.l;
  if k == 1 {
    pn := call pin_at(5);
    if sn == pn && i == 0 && CTL.u64[161] != 0 {
      ok := call str_table_ok(vis);
      if ok != 0 {
        r := call intern_lit_bytes(o, l);
        return (1, r)
      }
    };
    return (0, 0)
  };
  if k == 2 {
    pn := call pin_at(51);
    if sn == pn && i == 0 {
      ok := call byte_lit_stored(vis);
      if ok != 0 {
        ok := call byte_table_ok(vis);
        if ok != 0 {
          r := call byte_lit_data(c);
          return (1, r)
        }
      }
    };
    return (0, 0)
  };
  return (0, 0)
}

/-! ## The old string-literal rule (con-leche task 662) -/

/-- `defn_lp_free_ty_is(found, p, t)`: the record at `p` is a level-free definition of type `t`. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:760-770 ConRon.Arena.defnLpFreeTyIs
@[no_expose, l_impl ConRon.Arena.defnLpFreeTyIs]
def defnLpFreeTyIsL : FunDecl := lfn (found, p, t) locals () {
  if found == 0 { return 0 };
  if EREC⦃p⦄ != 1 { return 0 };
  if EREC⦃p + ⟪CI.cv + CV.lpsLen⟫⦄ != 0 { return 0 };
  return u64(EREC⦃p + ⟪CI.cv + CV.type⟫⦄ == t)
}

/-- `arrow_consts(a, b)`: `.forallE (.const a []) (.const b [])`, interned. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:772-780 ConRon.Arena.arrowConsts
@[no_expose, l_impl ConRon.Arena.arrowConsts]
def arrowConstsL : FunDecl := lfn (a, b) locals (ac, bc, r) {
  ac := call const_e(a);
  bc := call const_e(b);
  r := call mk_forall(ac, bc);
  return r
}

/-- `list_char_ty()`: `List.{0} Char`, interned. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:921-928 ConRon.Arena.listCharTy
@[no_expose, l_impl ConRon.Arena.listCharTy]
def listCharTyL : FunDecl := lfn () locals (ln, lc, ch, cc, r) {
  ln := call pin_at(7);
  lc := call const_e_zero(ln);
  ch := call pin_at(10);
  cc := call const_e(ch);
  r := call mk_app(lc, cc);
  return r
}

/-- `char_of_nat_ok(found, p)`: a level-free definition `Char.ofNat : Nat → Char`. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:930-937 ConRon.Arena.charOfNatOk
@[no_expose, l_impl ConRon.Arena.charOfNatOk]
def charOfNatOkL : FunDecl := lfn (found, p) locals (nt, ch, t, r) {
  nt := call pin_at(1);
  ch := call pin_at(10);
  t := call arrow_consts(nt, ch);
  r := call defn_lp_free_ty_is(found, p, t);
  return r
}

/-- `string_of_list_ok(found, p)`: a level-free definition `String.ofList : List.{0} Char →
String`. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:939-947 ConRon.Arena.stringOfListOk
@[no_expose, l_impl ConRon.Arena.stringOfListOk]
def stringOfListOkL : FunDecl := lfn (found, p) locals (lct, sn, sc, t, r) {
  lct := call list_char_ty();
  sn := call pin_at(5);
  sc := call const_e(sn);
  t := call mk_forall(lct, sc);
  r := call defn_lp_free_ty_is(found, p, t);
  return r
}

/-- `of_list_on(vis)`: the old rule's guard: `String`'s table, `String.ofList` and `Char.ofNat`
definitions of their types, `Char : Type`. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:949-961 ConRon.Arena.ofListOn
@[no_expose, l_impl ConRon.Arena.ofListOn]
def ofListOnL : FunDecl := lfn (vis) locals (ok, n, f, q, r) {
  ok := call str_table_ok(vis);
  if ok == 0 { return 0 };
  n := call pin_at(6);
  (f, q) := call env_find(n, vis);
  ok := call string_of_list_ok(f, q);
  if ok == 0 { return 0 };
  n := call pin_at(11);
  (f, q) := call env_find(n, vis);
  ok := call char_of_nat_ok(f, q);
  if ok == 0 { return 0 };
  n := call pin_at(10);
  (f, q) := call env_find(n, vis);
  r := call char_ty_ok(f, q);
  return r
}

/-- `str_of_list_expand(vis, a, b)`: a string literal `a` against an application `b` of the
level-free constant `String.ofList` is `(1, strLitOfList a)` where `of_list_on` holds; `(0, 0)`
otherwise. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:963-990 ConRon.Arena.strOfListExpand
@[no_expose, l_impl ConRon.Arena.strOfListExpand]
def strOfListExpandL : FunDecl := lfn (vis, a, b) locals (t, i, f, el, sl, ok, x) {
  if ⟦a⟧.tag != 8 { return (0, 0) };
  if ⟦b⟧.tag != 4 { return (0, 0) };
  (t, i) := node LIT⟦a⟧;
  if LIT⟨t, i⟩.kind != 1 { return (0, 0) };
  (t, i) := node APP⟦b⟧;
  f := APP⟨t, i⟩.f;
  if ⟦f⟧.tag != 3 { return (0, 0) };
  (t, i) := node CONST⟦f⟧;
  el := call pin_word(52);
  sl := call pin_at(6);
  if CONST⟨t, i⟩.us == el && CONST⟨t, i⟩.n == sl {
    ok := call of_list_on(vis);
    if ok != 0 {
      x := call str_lit_ctor(a);
      return (1, x)
    }
  };
  return (0, 0)
}

/-- The functions of this file, bound to their names (the checker program's assembly reads them). -/
def litProjFns : Prog :=
  [("byte_lit_stored", byteLitStoredL), ("proj_table_ok", projTableOkL), ("str_table_ok", strTableOkL),
   ("byte_table_ok", byteTableOkL), ("const_e_zero", constEZeroL),
   ("byte_lit_cons_spine", byteLitConsSpineL), ("byte_lit_data", byteLitDataL), ("lit_proj", litProjL),
   ("defn_lp_free_ty_is", defnLpFreeTyIsL), ("arrow_consts", arrowConstsL),
   ("list_char_ty", listCharTyL), ("char_of_nat_ok", charOfNatOkL),
   ("string_of_list_ok", stringOfListOkL), ("of_list_on", ofListOnL),
   ("str_of_list_expand", strOfListExpandL)]

end L.Arena
