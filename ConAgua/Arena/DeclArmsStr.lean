module

public import ConAgua.Arena.DeclArmsByte
import ConAgua.Census.Attr

@[expose] public section

/-!
# `checkDecl`'s string gates in L (lane `ronsync17`, helper `ronsync17-gates`)

lean4#16917 (con-leche tasks 657, 662). Twin: con-ron's `DeclCheck.lean`, "The UTF-8 certificates
of the string literal (task #657), and the certificates of the old string-literal rule (task
#662)". The two `String` gates around the declaration (`strGateBefore`, `strGateAfter`) are in
`DeclStep.lean`, beside `check_decl`.

* **The UTF-8 certificate statements** (`List (Nat × List EIdx × EIdx)`): an `IW` slice of
  pointers to 4-word `IW` records `[vars, hyps.off, hyps.len, concl]`, the hypotheses an `IW`
  slice.
* **The telescope statements** (`List (List EIdx × EIdx)`): an `IW` slice of pointers to 3-word
  records `[tys.off, tys.len, concl]` (the `Nat.div` certificates' layout).
* **The five UTF-8 ranges** (`utf8Ranges`, `List (List EIdx × List EIdx)`): an `IW` slice of five
  pointers to 4-word records `[hyps.off, hyps.len, bytes.off, bytes.len]`. `utf8RangeHypsGo`'s
  recursion over the constant `utf8Bounds` is unrolled (`utf8_range_hyps`: the nine hypotheses in
  the recursion's interning order, one 9-word record, each range's hypotheses a slice of it);
  `utf8RangeBytes` writes its seven bytes as the 13 words of the five ranges' byte lists.
* `OfListCtxA` is a 9-word `IW` record in the twin's field order: `charTy, listChar, listU8, c, n,
  l, t, validT, heq`.
* A pin variant's new fields are read off its 54-word `EREC` record (`Rom/PinRead.lean`): the
  pins `stringPin`, `ofListPin` at words `40`, `41`; the proof lists `stringProofs`,
  `ofListProofs`, `charOfNatProofs` as slices `(off, len)` at `42‥47`, copied into `IW` by
  `er_to_iw` as `div_mod_cert_proofs`'s; the type-pin lists `stringTypePins`, `ofListTypePins`,
  `charOfNatTypePins` at `48‥53`, `EREC` slices of pairs as `div_mod_type_pins`'.
* Every variant loop's step is a boolean decision, as the twin's; the decline messages are the
  twin's fixed parts.
-/

namespace L.Ind

open L.Arena

/-! ## The statements' pieces -/

/-- `ble_true(a, b)`: `Eq.{1} Bool (Nat.ble a b) Bool.true`. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:723-734 ConRon.Arena.bleTrue
@[no_expose, l_impl ConRon.Arena.bleTrue]
def bleTrueL : FunDecl := lfn (a, b) locals (bl, x, bn, bty, btn, bt, r) {
  bl := call pin_at(19);
  x := call nat_ap2(bl, a, b);
  bn := call pin_at(28);
  bty := call const_e(bn);
  btn := call pin_at(29);
  bt := call const_e(btn);
  r := call eq_at1(bty, x, bt);
  return r
}

/-- `lit_k(k)`: the numeral `k`, interned. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:736-740 ConRon.Arena.litK
@[no_expose, l_impl ConRon.Arena.litK]
def litKL : FunDecl := lfn (k) locals (r) {
  r := call rom_lit(k);
  return r
}

/-- `utf8_geq(n, k)`: `Nat.ble (lit k) n = true`. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:742-747 ConRon.Arena.utf8Geq
@[no_expose, l_impl ConRon.Arena.utf8Geq]
def utf8GeqL : FunDecl := lfn (n, k) locals (lk, r) {
  lk := call lit_k(k);
  r := call ble_true(lk, n);
  return r
}

/-- `utf8_leq(n, k)`: `Nat.ble n (lit k) = true`. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:749-754 ConRon.Arena.utf8Leq
@[no_expose, l_impl ConRon.Arena.utf8Leq]
def utf8LeqL : FunDecl := lfn (n, k) locals (lk, r) {
  lk := call lit_k(k);
  r := call ble_true(n, lk);
  return r
}

/-- `utf8_u(x)`: `UInt8.ofNat x`. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:756-761 ConRon.Arena.utf8U
@[no_expose, l_impl ConRon.Arena.utf8U]
def utf8UL : FunDecl := lfn (x) locals (on, r) {
  on := call pin_at(57);
  r := call nat_ap1(on, x);
  return r
}

/-- `utf8_byte(n, d, m, k)`: `UInt8.ofNat (Nat.add (Nat.mod q (lit m)) (lit k))`, `q` the code
point `n` itself (`d = 1`) or `Nat.div n (lit d)`. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:763-779 ConRon.Arena.utf8Byte
@[no_expose, l_impl ConRon.Arena.utf8Byte]
def utf8ByteL : FunDecl := lfn (n, d, m, k) locals (q, ld, dv, lm, mo, r, lk, ad, s, u) {
  q := n;
  if d != 1 {
    ld := call lit_k(d);
    dv := call pin_at(20);
    q := call nat_ap2(dv, n, ld)
  };
  lm := call lit_k(m);
  mo := call pin_at(21);
  r := call nat_ap2(mo, q, lm);
  lk := call lit_k(k);
  ad := call pin_at(14);
  s := call nat_ap2(ad, r, lk);
  u := call utf8_u(s);
  return u
}

/-- `utf8_range_hyps(n)`: the five ranges' hypotheses, `utf8RangeHypsGo n true utf8Bounds`
unrolled: `leq 127`, `geq 128`, `leq 2047`, `geq 2048`, `leq 55295`, `geq 57344`, `leq 65535`,
`geq 65536`, `leq 1114111`, interned in that order, as a 9-word `IW` record. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:804-808 ConRon.Arena.utf8RangeHyps
-- con-ron: ConRon/Arena/DeclCheck.lean:788-802 ConRon.Arena.utf8RangeHypsGo
-- con-ron: ConRon/Arena/DeclCheck.lean:781-786 ConRon.Arena.utf8Bounds
@[no_expose, l_impl ConRon.Arena.utf8RangeHyps]
-- Shape note: the twin's recursion over the constant `utf8Bounds` unrolled; same terms, same
-- interning order.
def utf8RangeHypsL : FunDecl := lfn (n) locals (h0, g1, h1, g2, h2, g3, h3, g4, h4, q) {
  h0 := call utf8_leq(n, 127);
  g1 := call utf8_geq(n, 128);
  h1 := call utf8_leq(n, 2047);
  g2 := call utf8_geq(n, 2048);
  h2 := call utf8_leq(n, 55295);
  g3 := call utf8_geq(n, 57344);
  h3 := call utf8_leq(n, 65535);
  g4 := call utf8_geq(n, 65536);
  h4 := call utf8_leq(n, 1114111);
  q := call iw_alloc(9);
  IW.u64[q] := h0; IW.u64[q + 1] := g1; IW.u64[q + 2] := h1; IW.u64[q + 3] := g2;
  IW.u64[q + 4] := h2; IW.u64[q + 5] := g3; IW.u64[q + 6] := h3; IW.u64[q + 7] := g4;
  IW.u64[q + 8] := h4;
  return q
}

/-- `utf8_range_bytes(n)`: the five ranges' bytes, each byte interned once in the twin's order
(`u n`, `tail`, `mid 64`, `mid 4096`, `lead 64 32 192`, `lead 4096 16 224`, `lead 262144 8 240`),
written as the 13 words `[u n | lead2, tail | lead3, mid64, tail | lead3, mid64, tail | lead4,
mid4096, mid64, tail]`. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:810-824 ConRon.Arena.utf8RangeBytes
@[no_expose, l_impl ConRon.Arena.utf8RangeBytes]
def utf8RangeBytesL : FunDecl :=
    lfn (n) locals (un, tail, mid64, mid4096, lead2, lead3, lead4, q) {
  un := call utf8_u(n);
  tail := call utf8_byte(n, 1, 64, 128);
  mid64 := call utf8_byte(n, 64, 64, 128);
  mid4096 := call utf8_byte(n, 4096, 64, 128);
  lead2 := call utf8_byte(n, 64, 32, 192);
  lead3 := call utf8_byte(n, 4096, 16, 224);
  lead4 := call utf8_byte(n, 262144, 8, 240);
  q := call iw_alloc(13);
  IW.u64[q] := un;
  IW.u64[q + 1] := lead2; IW.u64[q + 2] := tail;
  IW.u64[q + 3] := lead3; IW.u64[q + 4] := mid64; IW.u64[q + 5] := tail;
  IW.u64[q + 6] := lead3; IW.u64[q + 7] := mid64; IW.u64[q + 8] := tail;
  IW.u64[q + 9] := lead4; IW.u64[q + 10] := mid4096; IW.u64[q + 11] := mid64;
  IW.u64[q + 12] := tail;
  return q
}

/-- `range_rec(ho, hl, bo, bl)`: one range's record `[ho, hl, bo, bl]`. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:826-834 ConRon.Arena.utf8Ranges
@[no_expose] def rangeRec : FunDecl := lfn (ho, hl, bo, bl) locals (q) {
  q := call iw_alloc(4);
  IW.u64[q] := ho; IW.u64[q + 1] := hl; IW.u64[q + 2] := bo; IW.u64[q + 3] := bl;
  return q
}

/-- `utf8_ranges(n)`: **the five UTF-8 ranges over the code point `n`**: the hypotheses, then the
bytes, zipped into five range records (an `IW` slice). -/
-- con-ron: ConRon/Arena/DeclCheck.lean:826-834 ConRon.Arena.utf8Ranges
@[no_expose, l_impl ConRon.Arena.utf8Ranges]
def utf8RangesL : FunDecl := lfn (n) locals (hq, bq, o, r) {
  hq := call utf8_range_hyps(n);
  bq := call utf8_range_bytes(n);
  o := call iw_alloc(5);
  r := call range_rec(hq, 1, bq, 1); IW.u64[o] := r;
  r := call range_rec(hq + 1, 2, bq + 1, 2); IW.u64[o + 1] := r;
  r := call range_rec(hq + 3, 2, bq + 3, 3); IW.u64[o + 2] := r;
  r := call range_rec(hq + 5, 2, bq + 6, 3); IW.u64[o + 3] := r;
  r := call range_rec(hq + 7, 2, bq + 9, 4); IW.u64[o + 4] := r;
  return (o, 5)
}

/-- `bytes_onto(o, l, t)`: the bytes of the `IW` slice `(o, l)` in front of the byte list `t`, the
innermost cell first. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:836-844 ConRon.Arena.bytesOnto
@[no_expose, l_impl ConRon.Arena.bytesOnto]
def bytesOntoL : FunDecl := lfn (o, l, t) locals (r, c) {
  if l == 0 { return t };
  r := call bytes_onto(o + 1, l - 1, t);
  c := call byte_list_cons(IW.u64[o], r);
  return c
}

/-- `cert_utf8_valid(bs)`: `ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk.{0} UInt8 bs))`. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:846-852 ConRon.Arena.utf8Valid
@[no_expose, l_impl ConRon.Arena.utf8Valid]
def utf8ValidL : FunDecl := lfn (bs) locals (vn, ba, r) {
  vn := call pin_at(52);
  ba := call byte_array_of_list(bs);
  r := call nat_ap1(vn, ba);
  return r
}

/-- `list_u8_ty()`: `List.{0} UInt8`. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:854-862 ConRon.Arena.listU8Ty
@[no_expose, l_impl ConRon.Arena.listU8Ty]
def listU8TyL : FunDecl := lfn () locals (ln, lc, un, uc, r) {
  ln := call pin_at(7);
  lc := call const_e_zero(ln);
  un := call pin_at(56);
  uc := call const_e(un);
  r := call mk_app(lc, uc);
  return r
}

/-! ## The UTF-8 certificates (task #657) -/

/-- `stmt4(vars, ho, hl, concl)`: one UTF-8 certificate statement's record. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:875-888 ConRon.Arena.strCertStmts
@[no_expose] def stmt4 : FunDecl := lfn (vars, ho, hl, concl) locals (q) {
  q := call iw_alloc(4);
  IW.u64[q] := vars; IW.u64[q + 1] := ho; IW.u64[q + 2] := hl; IW.u64[q + 3] := concl;
  return q
}

/-- `str_cert_steps(l, vl, ro, rl, dst)`: the range statements `∀ (_ : valid l), valid (bs ++ l)`
of the ranges `(ro, rl)`, written to `IW[dst‥]` in order. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:864-873 ConRon.Arena.strCertSteps
@[no_expose, l_impl ConRon.Arena.strCertSteps]
def strCertStepsL : FunDecl := lfn (l, vl, ro, rl, dst) locals (r, bl, vb, stp, q, u) {
  if rl == 0 { return 0 };
  r := IW.u64[ro];
  bl := call bytes_onto(IW.u64[r + 2], IW.u64[r + 3], l);
  vb := call cert_utf8_valid(bl);
  stp := call mk_forall(vl, vb);
  q := call stmt4(2, IW.u64[r], IW.u64[r + 1], stp);
  IW.u64[dst] := q;
  u := call str_cert_steps(l, vl, ro + 1, rl - 1, dst + 1);
  return 0
}

/-- `str_cert_stmts()`: **the pinned UTF-8 certificate statements**, open over `n := fvar 0 :
Nat`, `l := fvar 1 : List UInt8`: the empty list's (no variables, no hypotheses), then one per
range. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:875-888 ConRon.Arena.strCertStmts
@[no_expose, l_impl ConRon.Arena.strCertStmts]
def strCertStmtsL : FunDecl := lfn () locals (n, lty, l, nilE, vnil, vl, ro, rl, s, q, u) {
  n := call nat_var(0);
  lty := call list_u8_ty();
  l := call intern_fvar(1, lty);
  nilE := call byte_list_nil();
  vnil := call cert_utf8_valid(nilE);
  vl := call cert_utf8_valid(l);
  (ro, rl) := call utf8_ranges(n);
  s := call iw_alloc(1 + rl);
  q := call stmt4(0, 0, 0, vnil);
  IW.u64[s] := q;
  u := call str_cert_steps(l, vl, ro, rl, s + 1);
  return (s, 1 + rl)
}

/-- `str_cert_applied(proof, vars, ho, hl)`: the proof applied to `fvar 0 : Nat`, `fvar 1 : List
UInt8` and one `fvar` per hypothesis (one or two); a statement of no variables is its proof. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:890-911 ConRon.Arena.strCertApplied
@[no_expose, l_impl ConRon.Arena.strCertApplied]
def strCertAppliedL : FunDecl :=
    lfn (proof, vars, ho, hl) locals (n, lty, l, b1, base, f2, a1, f3, r) {
  if vars == 0 { return proof };
  n := call nat_var(0);
  lty := call list_u8_ty();
  l := call intern_fvar(1, lty);
  b1 := call mk_app(proof, n);
  base := call mk_app(b1, l);
  if hl == 1 {
    f2 := call intern_fvar(2, IW.u64[ho]);
    r := call mk_app(base, f2);
    return r
  };
  if hl == 2 {
    f2 := call intern_fvar(2, IW.u64[ho]);
    a1 := call mk_app(base, f2);
    f3 := call intern_fvar(3, IW.u64[ho + 1]);
    r := call mk_app(a1, f3);
    return r
  };
  return base
}

/-- `lit_cert_guard(vis, ho, hl, concl, proof)`: one certificate's syntactic guards: the proof
ground (`ground_guards`), the hypotheses' and the conclusion's constants resolving. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:913-925 ConRon.Arena.litCertGuard
@[no_expose, l_impl ConRon.Arena.litCertGuard]
def litCertGuardL : FunDecl := lfn (vis, ho, hl, concl, proof) locals (b) {
  b := call ground_guards(vis, proof);
  if b == 0 { return 0 };
  b := call consts_resolve_all(vis, ho, hl);
  if b == 0 { return 0 };
  b := call consts_resolve_ffast(vis, concl);
  return b
}

/-- `check_str_certs(vis, so, sl, po, pl)`: per certificate, the guards, the proof applied, its
type inferred and compared with the conclusion at depth 4; the lists must end together. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:927-945 ConRon.Arena.checkStrCerts
@[no_expose, l_impl ConRon.Arena.checkStrCerts]
def checkStrCertsL : FunDecl := lfn (vis, so, sl, po, pl) locals (s, g, a, tp, d) {
  if sl == 0 && pl == 0 { return 1 };
  if sl == 0 || pl == 0 { return 0 };
  s := IW.u64[so];
  g := call lit_cert_guard(vis, IW.u64[s + 1], IW.u64[s + 2], IW.u64[s + 3], IW.u64[po]);
  if g == 0 { return 0 };
  a := call str_cert_applied(IW.u64[po], IW.u64[s], IW.u64[s + 1], IW.u64[s + 2]);
  tp := call infer_type_core(vis, 4, a);
  d := call is_def_eq_core(vis, 4, tp, IW.u64[s + 3]);
  if d == 0 { return 0 };
  d := call check_str_certs(vis, so + 1, sl - 1, po + 1, pl - 1);
  return d
}

/-- `names_stored(vis, o, l)`: every name of the `IW` slice `(o, l)` stored. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:947-952 ConRon.Arena.namesStored
@[no_expose, l_impl ConRon.Arena.namesStored]
def namesStoredL : FunDecl := lfn (vis, o, l) locals (f, q, r) {
  if l == 0 { return 1 };
  (f, q) := call env_find(IW.u64[o], vis);
  if f == 0 { return 0 };
  r := call names_stored(vis, o + 1, l - 1);
  return r
}

/-- `char_of_nat_env_names(q)`: `[Nat.ble, Eq, Bool, Bool.true]` into `IW[q‥q+3]`. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:954-962 ConRon.Arena.charOfNatEnvNames
@[no_expose, l_impl ConRon.Arena.charOfNatEnvNames]
def charOfNatEnvNamesL : FunDecl := lfn (q) locals (a, b, c, d) {
  a := call pin_at(19); b := call pin_at(0); c := call pin_at(28); d := call pin_at(29);
  IW.u64[q] := a; IW.u64[q + 1] := b; IW.u64[q + 2] := c; IW.u64[q + 3] := d;
  return 0
}

/-- `str_cert_env_names()`: `[Nat.add, Nat.div, Nat.mod] ++ char_of_nat_env_names`, a 7-word `IW`
slice. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:964-972 ConRon.Arena.strCertEnvNames
@[no_expose, l_impl ConRon.Arena.strCertEnvNames]
def strCertEnvNamesL : FunDecl := lfn () locals (a, b, c, q, u) {
  a := call pin_at(14); b := call pin_at(20); c := call pin_at(21);
  q := call iw_alloc(7);
  IW.u64[q] := a; IW.u64[q + 1] := b; IW.u64[q + 2] := c;
  u := call char_of_nat_env_names(q + 3);
  return (q, 7)
}

/-- `defn_lp_free(found, p)`: the record at `p` a level-free definition. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:974-980 ConRon.Arena.defnLpFree
@[no_expose, l_impl ConRon.Arena.defnLpFree]
def defnLpFreeL : FunDecl := lfn (found, p) locals () {
  if found == 0 { return 0 };
  if EREC⦃p⦄ != 1 { return 0 };
  return u64(EREC⦃p + ⟪CI.cv + CV.lpsLen⟫⦄ == 0)
}

/-- `is_valid_utf8_ty_ok(found, p)`: the stored `ByteArray.IsValidUTF8` has no level parameters
and the type `ByteArray → Prop`, interned first (as the twin), then compared. -/
-- con-ron: ConRon/Arena/CoreDefs.lean:756-765 ConRon.Arena.isValidUTF8TyOk
@[no_expose, l_impl ConRon.Arena.isValidUTF8TyOk]
def isValidUTF8TyOkL : FunDecl := lfn (found, p) locals (lo, ll, ty, ba, bc, z, pr, t) {
  ba := call pin_at(51);
  bc := call const_e(ba);
  z := call pin_word(53);
  pr := call intern_sort(z);
  t := call mk_forall(bc, pr);
  if found == 0 { return 0 };
  (lo, ll, ty) := call str_cv(p);
  if ll == 0 && ty == t { return 1 };
  return 0
}

/-- `str_cert_env_guard(vis)`: the certificates' environment: the byte array literal's support,
the statements' `Nat` operations, `Eq`, `Bool`, `Bool.true` stored, `List.utf8Encode` a level-free
definition, `ByteArray.IsValidUTF8 : ByteArray → Prop`. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:982-995 ConRon.Arena.strCertEnvGuard
@[no_expose, l_impl ConRon.Arena.strCertEnvGuard]
def strCertEnvGuardL : FunDecl := lfn (vis) locals (b, o, l, n, f, q) {
  b := call byte_lit_supported(vis);
  if b == 0 { return 0 };
  (o, l) := call str_cert_env_names();
  b := call names_stored(vis, o, l);
  if b == 0 { return 0 };
  n := call pin_at(50);
  (f, q) := call env_find(n, vis);
  b := call defn_lp_free(f, q);
  if b == 0 { return 0 };
  n := call pin_at(52);
  (f, q) := call env_find(n, vis);
  b := call is_valid_utf8_ty_ok(f, q);
  return b
}

/-- `defn_value(vis, c)`: `(1, value)` where `c` is a stored definition, `(0, 0)` otherwise. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:997-1003 ConRon.Arena.defnValue
@[no_expose, l_impl ConRon.Arena.defnValue]
def defnValueL : FunDecl := lfn (vis, c) locals (f, q) {
  (f, q) := call env_find(c, vis);
  if f == 0 { return (0, 0) };
  if EREC⦃q⦄ != 1 { return (0, 0) };
  return (1, EREC⦃q + ⟪CI.defnValue⟫⦄)
}

/-- `utf8_encode_stored(vis)`: the stored value of `List.utf8Encode` (`Sort 0` where it is not a
stored definition). -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1005-1015 ConRon.Arena.utf8EncodeStored
@[no_expose, l_impl ConRon.Arena.utf8EncodeStored]
def utf8EncodeStoredL : FunDecl := lfn (vis) locals (ue, f, v, z, s) {
  ue := call pin_at(50);
  (f, v) := call defn_value(vis, ue);
  if f != 0 { return v };
  z := call pin_word(53);
  s := call intern_sort(z);
  return s
}

/-- `check_str_certs_at(vis, so, sl, ps)`: one variant's attempt: its type pins, the stored
`List.utf8Encode` against its pin, its proofs. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1017-1030 ConRon.Arena.checkStrCertsAt
@[no_expose, l_impl ConRon.Arena.checkStrCertsAt]
def checkStrCertsAtL : FunDecl := lfn (vis, so, sl, ps) locals (o, l, b, ue, pn, po, pl) {
  o := EREC⦃ps + 48⦄; l := EREC⦃ps + 49⦄;
  b := call check_type_pins(vis, o, l);
  if b == 0 { return 0 };
  ue := call utf8_encode_stored(vis);
  pn := EREC⦃ps + 40⦄;
  b := call is_def_eq_core(vis, 0, ue, pn);
  if b == 0 { return 0 };
  o := EREC⦃ps + 42⦄; l := EREC⦃ps + 43⦄;
  (po, pl) := call er_to_iw(o, l);
  b := call check_str_certs(vis, so, sl, po, pl);
  return b
}

/-- `str_pin_guard_go(vis, so, sl, po, pl)`: the certificates' guards, zipped with the statements
(the shorter list ends it, `true`). -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1032-1043 ConRon.Arena.strPinGuardGo
@[no_expose, l_impl ConRon.Arena.strPinGuardGo]
def strPinGuardGoL : FunDecl := lfn (vis, so, sl, po, pl) locals (s, g) {
  if sl == 0 || pl == 0 { return 1 };
  s := IW.u64[so];
  g := call lit_cert_guard(vis, IW.u64[s + 1], IW.u64[s + 2], IW.u64[s + 3], IW.u64[po]);
  if g == 0 { return 0 };
  g := call str_pin_guard_go(vis, so + 1, sl - 1, po + 1, pl - 1);
  return g
}

/-- `str_pin_guard(vis, so, sl, ps)`: a variant's ground guard: its certificates' guards, its type
pins', its pin's. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1045-1055 ConRon.Arena.strPinGuard
@[no_expose, l_impl ConRon.Arena.strPinGuard]
def strPinGuardL : FunDecl := lfn (vis, so, sl, ps) locals (o, l, po, pl, b, pn) {
  o := EREC⦃ps + 42⦄; l := EREC⦃ps + 43⦄;
  (po, pl) := call er_to_iw(o, l);
  b := call str_pin_guard_go(vis, so, sl, po, pl);
  if b == 0 { return 0 };
  o := EREC⦃ps + 48⦄; l := EREC⦃ps + 49⦄;
  b := call type_pins_guard(vis, o, l);
  if b == 0 { return 0 };
  pn := EREC⦃ps + 40⦄;
  b := call ground_guards(vis, pn);
  return b
}

/-- `check_str_cert_loop(vis, so, sl, po, pl)`: **the variant loop of the UTF-8 certificates**
over the `IW` slice of variant records: the first whose guards pass and whose certificates check
admits `String`; none is a decline. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1057-1072 ConRon.Arena.checkStrCertLoop
@[no_expose, l_impl ConRon.Arena.checkStrCertLoop]
def checkStrCertLoopL : FunDecl := lfn (vis, so, sl, po, pl) locals (ps, g, r) {
  if pl == 0 { fail R_UNSUPPORTED_STRING_NO };
  ps := IW.u64[po];
  g := call str_pin_guard(vis, so, sl, ps);
  if g != 0 {
    r := call check_str_certs_at(vis, so, sl, ps);
    if r != 0 { return 0 }
  };
  r := call check_str_cert_loop(vis, so, sl, po + 1, pl - 1);
  return r
}

/-- `check_str_cert_pin(po, pl, vis)`: **the UTF-8 certificates' gate**, at the declaration that
stores `String`, in the view before it: the certificates' environment, then the statements (once)
and the variant loop over the variants `(po, pl)`. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1074-1087 ConRon.Arena.checkStrCertPin
@[no_expose, l_impl ConRon.Arena.checkStrCertPin]
def checkStrCertPinL : FunDecl := lfn (po, pl, vis) locals (b, so, sl, r) {
  b := call str_cert_env_guard(vis);
  if b == 0 { fail R_UNSUPPORTED_STRING_ENVIRONMENT };
  (so, sl) := call str_cert_stmts();
  r := call check_str_cert_loop(vis, so, sl, po, pl);
  return 0
}

/-! ## The old string-literal rule's certificates (task #662) -/

/-- `of_ba(bs, h)`: `String.ofByteArray ⟨⟨bs⟩⟩ h`. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1089-1094 ConRon.Arena.ofBA
@[no_expose, l_impl ConRon.Arena.ofBA]
def ofBAL : FunDecl := lfn (bs, h) locals (ob, ba, r) {
  ob := call pin_at(49);
  ba := call byte_array_of_list(bs);
  r := call nat_ap2(ob, ba, h);
  return r
}

/-- `eq_str(a, b)`: `Eq.{1} String a b`. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1096-1101 ConRon.Arena.eqStr
@[no_expose, l_impl ConRon.Arena.eqStr]
def eqStrL : FunDecl := lfn (a, b) locals (sn, sty, r) {
  sn := call pin_at(5);
  sty := call const_e(sn);
  r := call eq_at1(sty, a, b);
  return r
}

/-- `of_list_ctx_rest(q, ofl)`: the last two of `ofListCtx`'s terms, `h' := fvar 3 : valid t` and
`heq := String.ofList l = String.ofByteArray ⟨⟨t⟩⟩ h'`, into `IW[q + 8]` (the Rust's
`of_list_ctx_rest`). -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1120-1138 ConRon.Arena.ofListCtx
@[no_expose] def ofListCtxRest : FunDecl := lfn (q, ofl) locals (h1, ol, rhs, heq) {
  h1 := call intern_fvar(3, IW.u64[q + 7]);
  ol := call mk_app(ofl, IW.u64[q + 5]);
  rhs := call of_ba(IW.u64[q + 6], h1);
  heq := call eq_str(ol, rhs);
  IW.u64[q + 8] := heq;
  return 0
}

/-- `of_list_ctx(ofl)`: the `let` prefix of `ofListCtx` over the term `ofl` standing for
`String.ofList`, the 9-word record `[charTy, listChar, listU8, c, n, l, t, validT, heq]`. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1120-1138 ConRon.Arena.ofListCtx
@[no_expose, l_impl ConRon.Arena.ofListCtx]
def ofListCtxL : FunDecl :=
    lfn (ofl) locals (chn, charTy, c, n, listChar, l, listU8, t, validT, q, u) {
  chn := call pin_at(10);
  charTy := call const_e(chn);
  c := call intern_fvar(0, charTy);
  n := call char_code(c);
  listChar := call list_char_ty();
  l := call intern_fvar(1, listChar);
  listU8 := call list_u8_ty();
  t := call intern_fvar(2, listU8);
  validT := call cert_utf8_valid(t);
  q := call iw_alloc(9);
  IW.u64[q] := charTy; IW.u64[q + 1] := listChar; IW.u64[q + 2] := listU8; IW.u64[q + 3] := c;
  IW.u64[q + 4] := n; IW.u64[q + 5] := l; IW.u64[q + 6] := t; IW.u64[q + 7] := validT;
  u := call of_list_ctx_rest(q, ofl);
  return q
}

/-- `of_list_step_tys(cx, ho, hl, vbt)`: the step's binder types `[Char, List Char, List UInt8,
valid t, heq] ++ hyps ++ [valid bt]`, an `IW` slice. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1140-1157 ConRon.Arena.ofListStep
@[no_expose] def ofListStepTys : FunDecl := lfn (cx, ho, hl, vbt) locals (q, i) {
  q := call iw_alloc(6 + hl);
  IW.u64[q] := IW.u64[cx]; IW.u64[q + 1] := IW.u64[cx + 1]; IW.u64[q + 2] := IW.u64[cx + 2];
  IW.u64[q + 3] := IW.u64[cx + 7]; IW.u64[q + 4] := IW.u64[cx + 8];
  i := 0;
  while i < hl {
    IW.u64[q + 5 + i] := IW.u64[ho + i];
    i := i + 1
  };
  IW.u64[q + 5 + hl] := vbt;
  return (q, 6 + hl)
}

/-- `of_list_step(ofl, cx, ho, hl, bo, bl)`: one range's statement: `bt := bs ++ t`, `h := fvar (5
+ hyps.length) : valid bt`, the conclusion `String.ofList (c :: l) = String.ofByteArray ⟨⟨bt⟩⟩
h`; the 3-word statement record. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1140-1157 ConRon.Arena.ofListStep
@[no_expose, l_impl ConRon.Arena.ofListStep]
def ofListStepL : FunDecl :=
    lfn (ofl, cx, ho, hl, bo, bl) locals (bt, vbt, h, rhs, lcn, lcc, f1, f2, cl, lhs, concl, o, l, s) {
  bt := call bytes_onto(bo, bl, IW.u64[cx + 6]);
  vbt := call cert_utf8_valid(bt);
  h := call intern_fvar(5 + hl, vbt);
  rhs := call of_ba(bt, h);
  lcn := call pin_at(9);
  lcc := call const_e_zero(lcn);
  f1 := call mk_app(lcc, IW.u64[cx]);
  f2 := call mk_app(f1, IW.u64[cx + 3]);
  cl := call mk_app(f2, IW.u64[cx + 5]);
  lhs := call mk_app(ofl, cl);
  concl := call eq_str(lhs, rhs);
  (o, l) := call of_list_step_tys(cx, ho, hl, vbt);
  s := call rec3(o, l, concl);
  return s
}

/-- `of_list_steps_go(ofl, cx, ro, rl, dst)`: one `of_list_step` per range of `(ro, rl)`, written
to `IW[dst‥]` in order. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1159-1166 ConRon.Arena.ofListStepsGo
@[no_expose, l_impl ConRon.Arena.ofListStepsGo]
def ofListStepsGoL : FunDecl := lfn (ofl, cx, ro, rl, dst) locals (r, s, u) {
  if rl == 0 { return 0 };
  r := IW.u64[ro];
  s := call of_list_step(ofl, cx, IW.u64[r], IW.u64[r + 1], IW.u64[r + 2], IW.u64[r + 3]);
  IW.u64[dst] := s;
  u := call of_list_steps_go(ofl, cx, ro + 1, rl - 1, dst + 1);
  return 0
}

/-- `of_list_steps(ofl, cx, dst)`: the five range statements over `utf8_ranges` of the code point,
written to `IW[dst‥]`; returns the count. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1168-1173 ConRon.Arena.ofListSteps
@[no_expose, l_impl ConRon.Arena.ofListSteps]
def ofListStepsL : FunDecl := lfn (ofl, cx, dst) locals (ro, rl, u) {
  (ro, rl) := call utf8_ranges(IW.u64[cx + 4]);
  u := call of_list_steps_go(ofl, cx, ro, rl, dst);
  return rl
}

/-- `of_list_cert_stmts(ofl)`: **the pinned `String.ofList` certificate statements** over the term
`ofl`: the empty list's, then one per range; an `IW` slice of 3-word records. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1175-1191 ConRon.Arena.ofListCertStmts
@[no_expose, l_impl ConRon.Arena.ofListCertStmts]
def ofListCertStmtsL : FunDecl :=
    lfn (ofl) locals (cx, nilE, vnil, h0, rhs, lnn, lnc, nilC, lhs, c0, s, o, l, q, k) {
  cx := call of_list_ctx(ofl);
  nilE := call byte_list_nil();
  vnil := call cert_utf8_valid(nilE);
  h0 := call intern_fvar(0, vnil);
  rhs := call of_ba(nilE, h0);
  lnn := call pin_at(8);
  lnc := call const_e_zero(lnn);
  nilC := call mk_app(lnc, IW.u64[cx]);
  lhs := call mk_app(ofl, nilC);
  c0 := call eq_str(lhs, rhs);
  (o, l) := call sl_new1(vnil);
  q := call rec3(o, l, c0);
  s := call iw_alloc(6);
  IW.u64[s] := q;
  k := call of_list_steps(ofl, cx, s + 1);
  return (s, 1 + k)
}

/-- `char_of_nat_cert_stmts(ofn)`: **the pinned `Char.ofNat` certificate statements** over the
term `ofn`: `∀ n, Nat.ble n 55295 = true → charCode (ofn n) = n` and `∀ n, Nat.ble 57344 n = true →
Nat.ble n 1114111 = true → charCode (ofn n) = n`. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1193-1207 ConRon.Arena.charOfNatCertStmts
@[no_expose, l_impl ConRon.Arena.charOfNatCertStmts]
def charOfNatCertStmtsL : FunDecl :=
    lfn (ofn) locals (nn, natTy, n, on, cc, concl, h1, h2, h3, a, b, c, s) {
  nn := call pin_at(1);
  natTy := call const_e(nn);
  n := call intern_fvar(0, natTy);
  on := call mk_app(ofn, n);
  cc := call char_code(on);
  concl := call eq_at1(natTy, cc, n);
  h1 := call utf8_leq(n, 55295);
  h2 := call utf8_geq(n, 57344);
  h3 := call utf8_leq(n, 1114111);
  a := call iw_alloc(5);
  IW.u64[a] := natTy; IW.u64[a + 1] := h1;
  IW.u64[a + 2] := natTy; IW.u64[a + 3] := h2; IW.u64[a + 4] := h3;
  b := call rec3(a, 2, concl);
  c := call rec3(a + 2, 3, concl);
  s := call iw_alloc(2);
  IW.u64[s] := b; IW.u64[s + 1] := c;
  return (s, 2)
}

/-- `of_list_cert_stmts_at(c, v)`: the statements at the definition of `c` (`String.ofList` or
`Char.ofNat`), its value `v` standing for it. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1209-1214 ConRon.Arena.ofListCertStmtsAt
@[no_expose, l_impl ConRon.Arena.ofListCertStmtsAt]
def ofListCertStmtsAtL : FunDecl := lfn (c, v) locals (sl, o, l) {
  sl := call pin_at(6);
  if c == sl { (o, l) := call of_list_cert_stmts(v); return (o, l) };
  (o, l) := call char_of_nat_cert_stmts(v);
  return (o, l)
}

/-- `of_list_proofs_of(ps, isOfList)`: a variant's proofs of the certificates, the `EREC` slice. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1216-1220 ConRon.Arena.ofListProofsOf
@[no_expose, l_impl ConRon.Arena.ofListProofsOf]
def ofListProofsOfL : FunDecl := lfn (ps, isOfList) locals (o, l) {
  if isOfList != 0 { o := EREC⦃ps + 44⦄; l := EREC⦃ps + 45⦄; return (o, l) };
  o := EREC⦃ps + 46⦄; l := EREC⦃ps + 47⦄;
  return (o, l)
}

/-- `of_list_type_pins_of(ps, isOfList)`: a variant's type pins of the certificates. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1222-1225 ConRon.Arena.ofListTypePinsOf
@[no_expose, l_impl ConRon.Arena.ofListTypePinsOf]
def ofListTypePinsOfL : FunDecl := lfn (ps, isOfList) locals (o, l) {
  if isOfList != 0 { o := EREC⦃ps + 50⦄; l := EREC⦃ps + 51⦄; return (o, l) };
  o := EREC⦃ps + 52⦄; l := EREC⦃ps + 53⦄;
  return (o, l)
}

/-- `tele_applied(e, i, o, l)`: `e` applied to `fvar i`, `fvar (i + 1)`, … carrying the binder
types of the `IW` slice `(o, l)`. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1227-1234 ConRon.Arena.teleApplied
@[no_expose, l_impl ConRon.Arena.teleApplied]
def teleAppliedL : FunDecl := lfn (e, i, o, l) locals (f, a, r) {
  if l == 0 { return e };
  f := call intern_fvar(i, IW.u64[o]);
  a := call mk_app(e, f);
  r := call tele_applied(a, i + 1, o + 1, l - 1);
  return r
}

/-- `check_tele_certs(vis, so, sl, po, pl)`: per certificate, the guards, the proof applied to
its binders, its type inferred and compared with the conclusion at the depth of its binders; the
lists must end together. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1236-1254 ConRon.Arena.checkTeleCerts
@[no_expose, l_impl ConRon.Arena.checkTeleCerts]
def checkTeleCertsL : FunDecl := lfn (vis, so, sl, po, pl) locals (s, g, a, tp, d) {
  if sl == 0 && pl == 0 { return 1 };
  if sl == 0 || pl == 0 { return 0 };
  s := IW.u64[so];
  g := call lit_cert_guard(vis, IW.u64[s], IW.u64[s + 1], IW.u64[s + 2], IW.u64[po]);
  if g == 0 { return 0 };
  a := call tele_applied(IW.u64[po], 0, IW.u64[s], IW.u64[s + 1]);
  tp := call infer_type_core(vis, IW.u64[s + 1], a);
  d := call is_def_eq_core(vis, IW.u64[s + 1], tp, IW.u64[s + 2]);
  if d == 0 { return 0 };
  d := call check_tele_certs(vis, so + 1, sl - 1, po + 1, pl - 1);
  return d
}

/-- `of_list_proofs_at(c, v, o, l)`: the proofs of the `EREC` slice `(o, l)` with `c` replaced by
`v` (`subst_const_all`), an `IW` slice. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1256-1266 ConRon.Arena.ofListProofsAt
@[no_expose, l_impl ConRon.Arena.ofListProofsAt]
def ofListProofsAtL : FunDecl := lfn (c, v, o, l) locals (q, i, p) {
  q := call iw_alloc(l);
  i := 0;
  while i < l {
    p := call subst_const_all(c, v, 4000000000, EREC⦃o + i⦄);
    IW.u64[q + i] := p;
    i := i + 1
  };
  return (q, l)
}

/-- `check_of_list_certs_at(vis, isOfList, so, sl, ps, po, pl)`: one variant's attempt at the
substituted proofs `(po, pl)`: its type pins, for `String.ofList` the stored `List.utf8Encode`
against its pin, its proofs. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1268-1282 ConRon.Arena.checkOfListCertsAt
@[no_expose, l_impl ConRon.Arena.checkOfListCertsAt]
def checkOfListCertsAtL : FunDecl := lfn (vis, isOfList, so, sl, ps, po, pl) locals (o, l, b, ue, pn) {
  (o, l) := call of_list_type_pins_of(ps, isOfList);
  b := call check_type_pins(vis, o, l);
  if b == 0 { return 0 };
  if isOfList != 0 {
    ue := call utf8_encode_stored(vis);
    pn := EREC⦃ps + 41⦄;
    b := call is_def_eq_core(vis, 0, ue, pn);
    if b == 0 { return 0 }
  };
  b := call check_tele_certs(vis, so, sl, po, pl);
  return b
}

/-- `of_list_pin_guard_go(vis, so, sl, po, pl)`: the certificates' guards, zipped with the
statements. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1284-1293 ConRon.Arena.ofListPinGuardGo
@[no_expose, l_impl ConRon.Arena.ofListPinGuardGo]
def ofListPinGuardGoL : FunDecl := lfn (vis, so, sl, po, pl) locals (s, g) {
  if sl == 0 || pl == 0 { return 1 };
  s := IW.u64[so];
  g := call lit_cert_guard(vis, IW.u64[s], IW.u64[s + 1], IW.u64[s + 2], IW.u64[po]);
  if g == 0 { return 0 };
  g := call of_list_pin_guard_go(vis, so + 1, sl - 1, po + 1, pl - 1);
  return g
}

/-- `of_list_pin_guard(vis, isOfList, so, sl, ps, po, pl)`: a variant's ground guard at the
substituted proofs: the certificates' guards, the type pins', for `String.ofList` its pin's. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1295-1306 ConRon.Arena.ofListPinGuard
@[no_expose, l_impl ConRon.Arena.ofListPinGuard]
def ofListPinGuardL : FunDecl := lfn (vis, isOfList, so, sl, ps, po, pl) locals (b, o, l, pn) {
  b := call of_list_pin_guard_go(vis, so, sl, po, pl);
  if b == 0 { return 0 };
  (o, l) := call of_list_type_pins_of(ps, isOfList);
  b := call type_pins_guard(vis, o, l);
  if b == 0 { return 0 };
  if isOfList != 0 {
    pn := EREC⦃ps + 41⦄;
    b := call ground_guards(vis, pn);
    return b
  };
  return 1
}

/-- `check_of_list_loop(vis, c, v, isOfList, so, sl, vo, vl)`: **the variant loop of `c`'s
certificates** over the `IW` slice `(vo, vl)` of variant records: per variant its proofs
substituted once, the first whose guards pass and whose certificates check; none is a decline
naming `c`. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1308-1329 ConRon.Arena.checkOfListLoop
@[no_expose, l_impl ConRon.Arena.checkOfListLoop]
def checkOfListLoopL : FunDecl :=
    lfn (vis, c, v, isOfList, so, sl, vo, vl) locals (ps, o, l, po, pl, g, r) {
  if vl == 0 {
    if isOfList != 0 { fail R_UNSUPPORTED_STRING_OFLIST_NO };
    fail R_UNSUPPORTED_CHAR_OFNAT_NO
  };
  ps := IW.u64[vo];
  (o, l) := call of_list_proofs_of(ps, isOfList);
  (po, pl) := call of_list_proofs_at(c, v, o, l);
  g := call of_list_pin_guard(vis, isOfList, so, sl, ps, po, pl);
  if g != 0 {
    r := call check_of_list_certs_at(vis, isOfList, so, sl, ps, po, pl);
    if r != 0 { return 0 }
  };
  r := call check_of_list_loop(vis, c, v, isOfList, so, sl, vo + 1, vl - 1);
  return r
}

/-- `char_of_nat_env_guard(vis)`: the `Nat` literal's support, `Nat.ble`, `Eq`, `Bool`,
`Bool.true` stored. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1331-1339 ConRon.Arena.charOfNatEnvGuard
@[no_expose, l_impl ConRon.Arena.charOfNatEnvGuard]
def charOfNatEnvGuardL : FunDecl := lfn (vis) locals (b, q, u) {
  b := call nat_lit_supported(vis);
  if b == 0 { return 0 };
  q := call iw_alloc(4);
  u := call char_of_nat_env_names(q);
  b := call names_stored(vis, q, 4);
  return b
}

/-- `of_list_env_ok(vis, isOfList, ok2)`: **what `c`'s certificates need**, in the view before
its definition: `Char : Type` and the code point's projections, `ok2` (read at the extended view
by the caller), for `String.ofList` `String`'s table and the UTF-8 certificates' environment, for
`Char.ofNat` its statements'. The cited `&&` chain, short-circuiting. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1341-1356 ConRon.Arena.ofListEnvOk
@[no_expose, l_impl ConRon.Arena.ofListEnvOk]
def ofListEnvOkL : FunDecl := lfn (vis, isOfList, ok2) locals (ch, f, q, b) {
  ch := call pin_at(10);
  (f, q) := call env_find(ch, vis);
  b := call char_ty_ok(f, q);
  if b == 0 { return 0 };
  b := call char_tower_ok(vis);
  if b == 0 { return 0 };
  if ok2 == 0 { return 0 };
  if isOfList != 0 {
    b := call str_table_ok(vis);
    if b == 0 { return 0 };
    b := call str_cert_env_guard(vis);
    return b
  };
  b := call char_of_nat_env_guard(vis);
  return b
}

/-- `of_list_bytes_eq(v)`: `String.ofList`'s bytes against `List.utf8Encode`'s at an open list `l
:= fvar 0 : List Char`: `(proj String 0 (v l), List.utf8Encode l)`. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1358-1370 ConRon.Arena.ofListBytesEq
@[no_expose, l_impl ConRon.Arena.ofListBytesEq]
def ofListBytesEqL : FunDecl := lfn (v) locals (lct, l, vl, sn, lhs, ue, rhs) {
  lct := call list_char_ty();
  l := call intern_fvar(0, lct);
  vl := call mk_app(v, l);
  sn := call pin_at(5);
  lhs := call mk_proj(sn, 0, vl);
  ue := call pin_at(50);
  rhs := call nat_ap1(ue, l);
  return (lhs, rhs)
}

/-- `check_of_list_gate_at_fe2(vis2, c, isOfList)`: the two reads at the extended view: `c`
stored at its type, a level-free definition (`string_of_list_ok`/`char_of_nat_ok`), and its
stored value (`defn_value`): `(ok2, found, value)`. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1372-1379 ConRon.Arena.checkOfListGateAtFe2
@[no_expose, l_impl ConRon.Arena.checkOfListGateAtFe2]
def checkOfListGateAtFe2L : FunDecl := lfn (vis2, c, isOfList) locals (f, q, ok2, g, v) {
  (f, q) := call env_find(c, vis2);
  if isOfList != 0 { ok2 := call string_of_list_ok(f, q) }
  else { ok2 := call char_of_nat_ok(f, q) };
  (g, v) := call defn_value(vis2, c);
  return (ok2, g, v)
}

/-- `check_of_list_gate_at(vo, vl, vis, c, isOfList, ok2, g, v)`: the gate past the reads at the
extended view: the environment (`of_list_env_ok`), the stored value (`g == 0`: the twin's
internal error), for `String.ofList` its bytes (depth 1), then the statements and the variant
loop. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1381-1409 ConRon.Arena.checkOfListGateAt
@[no_expose, l_impl ConRon.Arena.checkOfListGateAt]
def checkOfListGateAtL : FunDecl :=
    lfn (vo, vl, vis, c, isOfList, ok2, g, v) locals (b, lhs, rhs, so, sl, r) {
  b := call of_list_env_ok(vis, isOfList, ok2);
  if b == 0 {
    if isOfList != 0 { fail R_UNSUPPORTED_STRING_OFLIST };
    fail R_UNSUPPORTED_CHAR_OFNAT
  };
  if g == 0 { abort };
  if isOfList != 0 {
    (lhs, rhs) := call of_list_bytes_eq(v);
    b := call is_def_eq_core(vis, 1, lhs, rhs);
    if b == 0 { fail R_NONSTANDARD_STRING_OFLIST }
  };
  (so, sl) := call of_list_cert_stmts_at(c, v);
  r := call check_of_list_loop(vis, c, v, isOfList, so, sl, vo, vl);
  return 0
}

/-- `check_of_list_gate(vis, p, c)`: **the old string-literal rule's gate at a definition**: at
`String.ofList` or `Char.ofNat`, the record `p` pushed for the reads at the extended view and
popped (`env_pop_temp`, `env_set_flags`, as `check_div_mod_pin`), then the gate at `vis` over the
ROM's variants (`rom_pin_sets()`, the twin's `pins`, read once the name is one of the two); any
other name passes. Returns the view. -/
-- con-ron: ConRon/Arena/DeclCheck.lean:1411-1434 ConRon.Arena.checkOfListGate
@[no_expose, l_impl ConRon.Arena.checkOfListGate]
def checkOfListGateL : FunDecl :=
    -- Shape note: the twin takes `pins` as an argument; L reads the ROM's variants only once `c`
    -- is one of the two names (no `IW` copy at every other definition).
    lfn (vis, p, c) locals (b, vo, vl, sl, isOfList, rc, rq, fn, fs, w, ok2, g, v, v2, z) {
  b := call of_list_gate_has(c);
  if b == 0 { return vis };
  (vo, vl) := call rom_pin_sets();
  sl := call pin_at(6);
  isOfList := u64(c == sl);
  (rc, rq) := call env_row_get(c);
  fn := CTL.u64[160];
  fs := CTL.u64[161];
  w := call env_push(vis, p);
  (ok2, g, v) := call check_of_list_gate_at_fe2(w, c, isOfList);
  v2 := call env_pop_temp(w, c, rc, rq);
  z := call env_set_flags(fn, fs);
  z := call check_of_list_gate_at(vo, vl, v2, c, isOfList, ok2, g, v);
  return v2
}

/-! ## The module's program -/

/-- This module's functions. -/
def declArmsStrFns : Prog :=
  [("ble_true", bleTrueL), ("lit_k", litKL), ("utf8_geq", utf8GeqL), ("utf8_leq", utf8LeqL),
   ("utf8_u", utf8UL), ("utf8_byte", utf8ByteL), ("utf8_range_hyps", utf8RangeHypsL),
   ("utf8_range_bytes", utf8RangeBytesL), ("range_rec", rangeRec), ("utf8_ranges", utf8RangesL),
   ("bytes_onto", bytesOntoL), ("cert_utf8_valid", utf8ValidL), ("list_u8_ty", listU8TyL),
   ("stmt4", stmt4), ("str_cert_steps", strCertStepsL), ("str_cert_stmts", strCertStmtsL),
   ("str_cert_applied", strCertAppliedL), ("lit_cert_guard", litCertGuardL),
   ("check_str_certs", checkStrCertsL), ("names_stored", namesStoredL),
   ("char_of_nat_env_names", charOfNatEnvNamesL), ("str_cert_env_names", strCertEnvNamesL),
   ("defn_lp_free", defnLpFreeL), ("is_valid_utf8_ty_ok", isValidUTF8TyOkL), ("str_cert_env_guard", strCertEnvGuardL),
   ("defn_value", defnValueL), ("utf8_encode_stored", utf8EncodeStoredL),
   ("check_str_certs_at", checkStrCertsAtL), ("str_pin_guard_go", strPinGuardGoL),
   ("str_pin_guard", strPinGuardL), ("check_str_cert_loop", checkStrCertLoopL),
   ("check_str_cert_pin", checkStrCertPinL), ("of_ba", ofBAL), ("eq_str", eqStrL),
   ("of_list_ctx_rest", ofListCtxRest), ("of_list_ctx", ofListCtxL),
   ("of_list_step_tys", ofListStepTys), ("of_list_step", ofListStepL),
   ("of_list_steps_go", ofListStepsGoL), ("of_list_steps", ofListStepsL),
   ("of_list_cert_stmts", ofListCertStmtsL), ("char_of_nat_cert_stmts", charOfNatCertStmtsL),
   ("of_list_cert_stmts_at", ofListCertStmtsAtL), ("of_list_proofs_of", ofListProofsOfL),
   ("of_list_type_pins_of", ofListTypePinsOfL), ("tele_applied", teleAppliedL),
   ("check_tele_certs", checkTeleCertsL), ("of_list_proofs_at", ofListProofsAtL),
   ("check_of_list_certs_at", checkOfListCertsAtL), ("of_list_pin_guard_go", ofListPinGuardGoL),
   ("of_list_pin_guard", ofListPinGuardL), ("check_of_list_loop", checkOfListLoopL),
   ("char_of_nat_env_guard", charOfNatEnvGuardL), ("of_list_env_ok", ofListEnvOkL),
   ("of_list_bytes_eq", ofListBytesEqL), ("check_of_list_gate_at_fe2", checkOfListGateAtFe2L),
   ("check_of_list_gate_at", checkOfListGateAtL), ("check_of_list_gate", checkOfListGateL)]

end L.Ind
