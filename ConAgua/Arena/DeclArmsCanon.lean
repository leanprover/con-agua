module

public import ConAgua.Arena.IndIface
meta import ConAgua.Arena.IndIface

@[expose] public section

/-!
# `checkDecl`'s one-constant arms in L, part 1: comparisons of constants (lane `decls2`)

The twin's `Canon.lean` (the lockstep canonical-form comparisons `IConstantInfo.canonEq`,
`canonEqList`, …), `IConstantInfo.toConstantVal`, and the derived equalities the arms test
(`fe.find? n == some eqA`: `IConstantInfo`'s `DecidableEq`), on lane `induct`'s conventions
(`IndIface.lean`).

* Constant records and constant values are `EREC` pointers (`decCI`/`decCV`, `EnvRec.lean`).
  A constant's level parameters are an `EREC` slice; the canonical comparisons take them as `IW`
  slices (`cv_lps`), as every list argument is. Recursor rules stay `EREC` slices of `Rule.size`-word
  records (`decRules`): `canon_rules_eq` and `rules_eq` take the `EREC` slice `(off, cnt)`.
* **Equality of decoded records is word equality**, except where the decoder forgets: a `Bool`
  word (`bool?`: any nonzero word is `true`, `b_eq`), the height of a non-regular hint
  (`hint_eq`), the fire slices of a plain rule. Handles compare as words: the stores intern each
  value once (`denoteE`/`denoteN`/`denoteL` injective), so handle equality is value equality —
  also for a literal (`canon_expr_eq`'s `.lit` clause compares handles).
* `canon_names(n)`: the numbered names `⟨0⟩ … ⟨n-1⟩` as an `IW` slice. The renaming context of a
  comparison is three `IW` slices, flattened: the two parameter lists `ps`, `ps'` and the
  numerals `cs` (`po, pl, qo, ql, co, cl`), then the fuel (a word, `coreWalkFuel` = `4·10^9` at
  the entry points), then the two handles.
-/

namespace L.Ind

open L.Arena

/-! ## Equalities of records (the twin's derived `BEq`/`DecidableEq`) -/

/-- `er_sl_eq(o1, l1, o2, l2)`: two `EREC` slices hold the same words. -/
-- con-ron: none — the derived list equality, over two `EREC` slices
@[no_expose] def erSlEq : FunDecl := lfn (o1, l1, o2, l2) locals (r) {
  if l1 != l2 { return 0 };
  if l1 == 0 { return 1 };
  if EREC⦃o1⦄ != EREC⦃o2⦄ { return 0 };
  r := call er_sl_eq(o1 + 1, l1 - 1, o2 + 1, l2 - 1);
  return r
}

/-- `b_eq(a, b)`: the two words decode to the same `Bool` (`bool?`). -/
-- con-ron: none — the derived `Bool` equality, at `bool?`'s decoding
@[no_expose] def bEq : FunDecl := lfn (a, b) locals () {
  if a == 0 { return u64(b == 0) };
  return u64(b != 0)
}

/-- `cv_eq(q, q')`: the derived equality of two constant values (name, level parameters, type). -/
-- con-ron: none — the derived `IConstantVal` equality
@[no_expose] def cvEq : FunDecl := lfn (q, r) locals (e, o1, l1, o2, l2) {
  if EREC⦃q⦄ != EREC⦃r⦄ { return 0 };
  o1 := EREC⦃q + ⟪CV.lpsOff⟫⦄;
  l1 := EREC⦃q + ⟪CV.lpsLen⟫⦄;
  o2 := EREC⦃r + ⟪CV.lpsOff⟫⦄;
  l2 := EREC⦃r + ⟪CV.lpsLen⟫⦄;
  e := call er_sl_eq(o1, l1, o2, l2);
  if e == 0 { return 0 };
  return u64(EREC⦃q + ⟪CV.type⟫⦄ == EREC⦃r + ⟪CV.type⟫⦄)
}

/-- `hint_eq(h, h')`: the hints at `h` (`decHint`: kind at `h`, height at `h + Hint.height`) are equal; the height
counts only for a regular hint (kind `2`). -/
-- con-ron: none — the derived `ReducibilityHint` equality, at `decHint`'s decoding
@[no_expose] def hintEq : FunDecl := lfn (h, g) locals () {
  if EREC⦃h⦄ != EREC⦃g⦄ { return 0 };
  if EREC⦃h⦄ == 2 { return u64(EREC⦃h + ⟪Hint.height⟫⦄ == EREC⦃g + ⟪Hint.height⟫⦄) };
  return 1
}

/-- `er_sl_at(p, q, i)`: the `EREC` slices at words `(p + i, p + i + 1)` and `(q + i, q + i + 1)` agree
(the words are loaded into locals before the call). -/
-- con-ron: none — plumbing of the derived record equalities
@[no_expose] def erSlAt : FunDecl := lfn (p, q, i) locals (o1, l1, o2, l2, e) {
  o1 := EREC⦃p + i⦄;
  l1 := EREC⦃p + i + 1⦄;
  o2 := EREC⦃q + i⦄;
  l2 := EREC⦃q + i + 1⦄;
  e := call er_sl_eq(o1, l1, o2, l2);
  return e
}

/-- `caps_eq_a(q, q')`: `eta`. -/
-- con-ron: none — the derived `IIndCaps` equality, at `decCaps`' decoding
@[no_expose] def capsEqA : FunDecl := lfn (q, r) locals (e) {
  e := call b_eq(EREC⦃q + ⟪Caps.eta⟫⦄, EREC⦃r + ⟪Caps.eta⟫⦄);
  return e
}

/-- `caps_eq_b(q, q')`: `nIdx`, `flags` (as `flagsOfWord` decodes them: both none, or both
present with the same five mask bits) and `neverZero`. -/
-- con-ron: none — the derived `IIndCaps` equality, at `decCaps`' decoding
@[no_expose] def capsEqB : FunDecl := lfn (q, r) locals (e) {
  if EREC⦃q + ⟪Caps.nIdx⟫⦄ != EREC⦃r + ⟪Caps.nIdx⟫⦄ { return 0 };
  if u64(EREC⦃q + ⟪Caps.flags⟫⦄ == 0) != u64(EREC⦃r + ⟪Caps.flags⟫⦄ == 0) { return 0 };
  if EREC⦃q + ⟪Caps.flags⟫⦄ != 0 && EREC⦃q + ⟪Caps.flags⟫⦄ & 31 != EREC⦃r + ⟪Caps.flags⟫⦄ & 31 {
    return 0
  };
  e := call b_eq(EREC⦃q + ⟪Caps.neverZero⟫⦄, EREC⦃r + ⟪Caps.neverZero⟫⦄);
  return e
}

/-- `caps_eq_c(q, q')`: `all`, `nparams`, `ctors`. -/
-- con-ron: none — the derived `IIndCaps` equality, at `decCaps`' decoding
@[no_expose] def capsEqC : FunDecl := lfn (q, r) locals (e) {
  e := call er_sl_at(q, r, ⟪Caps.allOff⟫);
  if e == 0 { return 0 };
  if EREC⦃q + ⟪Caps.nparams⟫⦄ != EREC⦃r + ⟪Caps.nparams⟫⦄ { return 0 };
  e := call er_sl_at(q, r, ⟪Caps.ctorsOff⟫);
  return e
}

/-- `caps_eq(q, q')`: two `IIndCaps` records (`decCaps`) are equal. -/
-- con-ron: none — the derived `IIndCaps` equality, at `decCaps`' decoding
@[no_expose] def capsEq : FunDecl := lfn (q, r) locals (e) {
  e := call caps_eq_a(q, r);
  if e == 0 { return 0 };
  e := call caps_eq_b(q, r);
  if e == 0 { return 0 };
  e := call caps_eq_c(q, r);
  return e
}

/-- `rule_eq_a(q, q')`: `ctor`, `nfields`, the fire kind (`RecLayout/Rule.lean`). -/
-- con-ron: ConRon/Arena/Canon.lean:180-194 ConRon.Arena.canonRulesEq
-- con-ron: CHANGED since 3824c0c8 — `ConRon.Arena.canonRulesEq` is gone upstream; re-check the L code and its proofs, then delete this line
@[no_expose] def ruleEqA : FunDecl := lfn (q, r) locals () {
  if EREC⦃q⦄ != EREC⦃r⦄ { return 0 };
  if EREC⦃q + ⟪Rule.nfields⟫⦄ != EREC⦃r + ⟪Rule.nfields⟫⦄ { return 0 };
  return u64(EREC⦃q + ⟪Rule.fire⟫⦄ == EREC⦃r + ⟪Rule.fire⟫⦄)
}

/-- `rule_eq_b(q, q')`: a nested fire's two slices (levels and pins), a `levels` fire's level
slice; a plain fire has none. -/
-- con-ron: ConRon/Arena/Canon.lean:180-194 ConRon.Arena.canonRulesEq
-- con-ron: CHANGED since 3824c0c8 — `ConRon.Arena.canonRulesEq` is gone upstream; re-check the L code and its proofs, then delete this line
@[no_expose] def ruleEqB : FunDecl := lfn (q, r) locals (e) {
  if EREC⦃q + ⟪Rule.fire⟫⦄ == 1 {
    e := call er_sl_at(q, r, ⟪Rule.lvlsOff⟫);
    if e == 0 { return 0 };
    e := call er_sl_at(q, r, ⟪Rule.pinsOff⟫);
    return e
  };
  if EREC⦃q + ⟪Rule.fire⟫⦄ == 2 {
    e := call er_sl_at(q, r, ⟪Rule.lvlsOff⟫);
    return e
  };
  return 1
}

/-- `rule_eq_but_rhs(q, q')`: two recursor rules (`decRule`) agree on every field but
`rhs` (the twin's `{ r with rhs := default } == { r' with rhs := default }`). -/
-- con-ron: ConRon/Arena/Canon.lean:180-194 ConRon.Arena.canonRulesEq
-- con-ron: CHANGED since 3824c0c8 — `ConRon.Arena.canonRulesEq` is gone upstream; re-check the L code and its proofs, then delete this line
@[no_expose] def ruleEqButRhs : FunDecl := lfn (q, r) locals (e) {
  e := call rule_eq_a(q, r);
  if e == 0 { return 0 };
  e := call rule_eq_b(q, r);
  return e
}

/-- `rules_eq(o, l, o', l')`: two `EREC` rule slices (`Rule.size`-word records) are equal. -/
-- con-ron: none — the derived `List IRecRule` equality
@[no_expose] def rulesEq : FunDecl := lfn (o1, l1, o2, l2) locals (e) {
  if l1 != l2 { return 0 };
  if l1 == 0 { return 1 };
  e := call rule_eq_but_rhs(o1, o2);
  if e == 0 { return 0 };
  if EREC⦃o1 + ⟪Rule.rhs⟫⦄ != EREC⦃o2 + ⟪Rule.rhs⟫⦄ { return 0 };
  e := call rules_eq(o1 + ⟪Rule.size⟫, l1 - 1, o2 + ⟪Rule.size⟫, l2 - 1);
  return e
}

/-- `ci_eq_rest(p, p', k)`: the equality of two records of the same kind `k ≤ 5` whose constant
values agree. -/
-- con-ron: none — the derived `IConstantInfo` equality (`fe.find? n == some pin`)
@[no_expose] def ciEqRest : FunDecl := lfn (p, q, k) locals (e, o1, l1, o2, l2) {
  if k == 1 {
    if EREC⦃p + ⟪CI.defnValue⟫⦄ != EREC⦃q + ⟪CI.defnValue⟫⦄ { return 0 };
    e := call hint_eq(p + ⟪CI.defnHint⟫, q + ⟪CI.defnHint⟫);
    return e
  };
  if k == 3 { e := call caps_eq(p + ⟪CI.indCaps⟫, q + ⟪CI.indCaps⟫); return e };
  if k == 4 {
    if EREC⦃p + ⟪CI.ctorNparams⟫⦄ != EREC⦃q + ⟪CI.ctorNparams⟫⦄ { return 0 };
    if EREC⦃p + ⟪CI.ctorNfields⟫⦄ != EREC⦃q + ⟪CI.ctorNfields⟫⦄ { return 0 };
    return u64(EREC⦃p + ⟪CI.ctorInduct⟫⦄ == EREC⦃q + ⟪CI.ctorInduct⟫⦄)
  };
  if k == 5 {
    if EREC⦃p + ⟪CI.recMajor⟫⦄ != EREC⦃q + ⟪CI.recMajor⟫⦄ { return 0 };
    if EREC⦃p + ⟪CI.recPrefix⟫⦄ != EREC⦃q + ⟪CI.recPrefix⟫⦄ { return 0 };
    o1 := EREC⦃p + ⟪CI.recRulesOff⟫⦄;
    l1 := EREC⦃p + ⟪CI.recRulesLen⟫⦄;
    o2 := EREC⦃q + ⟪CI.recRulesOff⟫⦄;
    l2 := EREC⦃q + ⟪CI.recRulesLen⟫⦄;
    e := call rules_eq(o1, l1, o2, l2);
    if e == 0 { return 0 };
    e := call b_eq(EREC⦃p + ⟪CI.recIsK⟫⦄, EREC⦃q + ⟪CI.recIsK⟫⦄);
    return e
  };
  return 1
}

/-- `ci_eq(p, p')`: the derived equality of two constant records (`decCI`), kind by kind. -/
-- con-ron: none — the derived `IConstantInfo` equality (`fe.find? n == some pin`)
@[no_expose] def ciEq : FunDecl := lfn (p, q) locals (k, e) {
  k := EREC⦃p⦄;
  if k != EREC⦃q⦄ { return 0 };
  if 5 < k { abort };
  e := call cv_eq(p + ⟪CI.cv⟫, q + ⟪CI.cv⟫);
  if e == 0 { return 0 };
  e := call ci_eq_rest(p, q, k);
  return e
}

/-! ## `toConstantVal` -/

/-- `ci_to_cv(p)`: `IConstantInfo.toConstantVal` → the constant value pointer: the inline one at
`p + CI.cv` (every constant record has it there). -/
-- con-ron: ConRon/Arena/Env.lean:172-176 ConRon.Arena.IConstantInfo.toConstantVal
@[no_expose, l_impl ConRon.Arena.IConstantInfo.toConstantVal]
def ciToCv : FunDecl := lfn (p) locals () {
  return p + ⟪CI.cv⟫
}

/-! ## The renaming -/

/-- `canon_names_go(i, n)`: the numbered names `⟨i⟩ … ⟨i + n - 1⟩`, interned, as an `IW` slice. -/
-- con-ron: ConRon/Arena/Canon.lean:52-63 ConRon.Arena.canonNamesGo
-- con-ron: CHANGED since 3824c0c8 — `ConRon.Arena.canonNamesGo` is gone upstream; re-check the L code and its proofs, then delete this line
@[no_expose, l_impl ConRon.Arena.canonNamesGo]
def canonNamesGo : FunDecl := lfn (i, n) locals (a, h, o, l, q, m) {
  if n == 0 { return (0, 0) };
  a := call intern_nanon();
  if 4294967296 <= a { abort };
  h := call intern_nnum(a, i);
  if 4294967296 <= h { abort };
  (o, l) := call canon_names_go(i + 1, n - 1);
  (q, m) := call sl_cons(h, o, l);
  return (q, m)
}

/-- `canon_names(n)`. -/
-- con-ron: ConRon/Arena/Canon.lean:65-67 ConRon.Arena.canonNames
-- con-ron: CHANGED since 3824c0c8 — `ConRon.Arena.canonNames` is gone upstream; re-check the L code and its proofs, then delete this line
@[no_expose, l_impl ConRon.Arena.canonNames]
def canonNames : FunDecl := lfn (n) locals (o, l) {
  (o, l) := call canon_names_go(0, n);
  return (o, l)
}

/-- `canon_name_map(po, pl, co, cl, n)`: the `i`-th parameter of `ps` becomes `cs[i]` (or stays,
past `cs`), anything else stays. -/
-- con-ron: ConRon/Arena/Canon.lean:69-77 ConRon.Arena.canonNameMap
-- con-ron: CHANGED since 3824c0c8 — `ConRon.Arena.canonNameMap` is gone upstream; re-check the L code and its proofs, then delete this line
@[no_expose, l_impl ConRon.Arena.canonNameMap]
def canonNameMap : FunDecl := lfn (po, pl, co, cl, n) locals (f, i, r) {
  (f, i) := call sl_find(po, pl, n);
  if f == 0 { return n };
  r := call sl_getd(co, cl, i, n);
  return r
}

/-! ## Levels -/

/-- `canon_level_eq(po, pl, qo, ql, co, cl, fuel, u, v)`: `canonLevelEq`, in lockstep on the two
level handles (`lv_node`'s tags: `0` zero, `1` succ, `2` max, `3` imax, `4` param). -/
-- con-ron: ConRon/Arena/Canon.lean:81-103 ConRon.Arena.canonLevelEq
-- con-ron: CHANGED since 3824c0c8 — `ConRon.Arena.canonLevelEq` is gone upstream; re-check the L code and its proofs, then delete this line
@[no_expose, l_impl ConRon.Arena.canonLevelEq]
def canonLevelEq : FunDecl :=
    lfn (po, pl, qo, ql, co, cl, fuel, u, v) locals (ta, a1, a2, tb, b1, b2, r, x, y) {
  if fuel == 0 { abort };
  (ta, a1, a2) := call lv_node(u);
  (tb, b1, b2) := call lv_node(v);
  if ta != tb { return 0 };
  if ta == 0 { return 1 };
  if ta == 1 {
    r := call canon_level_eq(po, pl, qo, ql, co, cl, fuel - 1, a1, b1);
    return r
  };
  if ta == 2 || ta == 3 {
    r := call canon_level_eq(po, pl, qo, ql, co, cl, fuel - 1, a1, b1);
    if r == 0 { return 0 };
    r := call canon_level_eq(po, pl, qo, ql, co, cl, fuel - 1, a2, b2);
    return r
  };
  if ta == 4 {
    x := call canon_name_map(po, pl, co, cl, a1);
    y := call canon_name_map(qo, ql, co, cl, b1);
    return u64(x == y)
  };
  return 0
}

/-- `canon_level_list_eq(po, pl, qo, ql, co, cl, fuel, ao, al, bo, bl)`: two `IW` slices of level
handles, pairwise. -/
-- con-ron: ConRon/Arena/Canon.lean:105-115 ConRon.Arena.canonLevelListEq
-- con-ron: CHANGED since 3824c0c8 — `ConRon.Arena.canonLevelListEq` is gone upstream; re-check the L code and its proofs, then delete this line
@[no_expose, l_impl ConRon.Arena.canonLevelListEq]
def canonLevelListEq : FunDecl :=
    lfn (po, pl, qo, ql, co, cl, fuel, ao, al, bo, bl) locals (r, u, v) {
  if al == 0 && bl == 0 { return 1 };
  if al == 0 || bl == 0 { return 0 };
  u := IW.u64[ao];
  v := IW.u64[bo];
  r := call canon_level_eq(po, pl, qo, ql, co, cl, fuel, u, v);
  if r == 0 { return 0 };
  r := call canon_level_list_eq(po, pl, qo, ql, co, cl, fuel, ao + 1, al - 1, bo + 1, bl - 1);
  return r
}

/-- `canon_levels_eq(po, pl, qo, ql, co, cl, fuel, us, vs)`: at two level-list handles. -/
-- con-ron: ConRon/Arena/Canon.lean:117-121 ConRon.Arena.canonLevelsEq
-- con-ron: CHANGED since 3824c0c8 — `ConRon.Arena.canonLevelsEq` is gone upstream; re-check the L code and its proofs, then delete this line
@[no_expose, l_impl ConRon.Arena.canonLevelsEq]
def canonLevelsEq : FunDecl :=
    lfn (po, pl, qo, ql, co, cl, fuel, us, vs) locals (ao, al, bo, bl, r) {
  (ao, al) := call view_ls(us);
  (bo, bl) := call view_ls(vs);
  r := call canon_level_list_eq(po, pl, qo, ql, co, cl, fuel, ao, al, bo, bl);
  return r
}

/-! ## Terms -/

/-- `canon_expr_eq(po, pl, qo, ql, co, cl, fuel, a, b)`: `canonExprEq`, both views first. -/
-- con-ron: ConRon/Arena/Canon.lean:125-163 ConRon.Arena.canonExprEq
-- con-ron: CHANGED since 3824c0c8 — `ConRon.Arena.canonExprEq` is gone upstream; re-check the L code and its proofs, then delete this line
@[no_expose, l_impl ConRon.Arena.canonExprEq]
def canonExprEq : FunDecl :=
    lfn (po, pl, qo, ql, co, cl, fuel, a, b) locals (t, x, y, z, s, x2, y2, z2, r) {
  if fuel == 0 { abort };
  (t, x, y, z) := call e_view(a);
  (s, x2, y2, z2) := call e_view(b);
  if t != s { return 0 };
  if t == 0 { return u64(x == x2) };
  if t == 1 {
    if x != x2 { return 0 };
    r := call canon_expr_eq(po, pl, qo, ql, co, cl, fuel - 1, y, y2);
    return r
  };
  if t == 2 {
    r := call canon_level_eq(po, pl, qo, ql, co, cl, fuel - 1, x, x2);
    return r
  };
  if t == 3 {
    if x != x2 { return 0 };
    r := call canon_levels_eq(po, pl, qo, ql, co, cl, fuel - 1, y, y2);
    return r
  };
  if t == 4 || t == 5 || t == 6 {
    r := call canon_expr_eq(po, pl, qo, ql, co, cl, fuel - 1, x, x2);
    if r == 0 { return 0 };
    r := call canon_expr_eq(po, pl, qo, ql, co, cl, fuel - 1, y, y2);
    return r
  };
  if t == 7 {
    r := call canon_expr_eq(po, pl, qo, ql, co, cl, fuel - 1, x, x2);
    if r == 0 { return 0 };
    r := call canon_expr_eq(po, pl, qo, ql, co, cl, fuel - 1, y, y2);
    if r == 0 { return 0 };
    r := call canon_expr_eq(po, pl, qo, ql, co, cl, fuel - 1, z, z2);
    return r
  };
  if t == 8 { return u64(a == b) };
  if x != x2 || y != y2 { return 0 };
  r := call canon_expr_eq(po, pl, qo, ql, co, cl, fuel - 1, z, z2);
  return r
}

/-! ## Constants -/

/-- `canon_ctx(cp, cq)`: the renaming context of two constant values: the interned numerals for
`cp`'s parameter count, then both parameter lists, as `(po, pl, qo, ql, co, cl)`. -/
-- con-ron: ConRon/Arena/Canon.lean:52-63 ConRon.Arena.canonNamesGo
-- con-ron: CHANGED since 3824c0c8 — `ConRon.Arena.canonNamesGo` is gone upstream; re-check the L code and its proofs, then delete this line
@[no_expose] def canonCtx : FunDecl := lfn (cp, cq) locals (n, co, cl, po, pl, qo, ql) {
  n := EREC⦃cp + ⟪CV.lpsLen⟫⦄;
  (co, cl) := call canon_names(n);
  (po, pl) := call cv_lps(cp);
  (qo, ql) := call cv_lps(cq);
  return (po, pl, qo, ql, co, cl)
}

/-- `cv_canon_eq(q, q')`: `IConstantVal.canonEq`: the names and the parameter counts first, then
the types under the renaming. -/
-- con-ron: ConRon/Arena/Canon.lean:167-178 ConRon.Arena.IConstantVal.canonEq
-- con-ron: CHANGED since 3824c0c8 — `ConRon.Arena.IConstantVal.canonEq` is gone upstream; re-check the L code and its proofs, then delete this line
@[no_expose, l_impl ConRon.Arena.IConstantVal.canonEq]
def cvCanonEq : FunDecl := lfn (q, r) locals (co, cl, po, pl, qo, ql, e, a, b) {
  if EREC⦃q⦄ != EREC⦃r⦄ || EREC⦃q + ⟪CV.lpsLen⟫⦄ != EREC⦃r + ⟪CV.lpsLen⟫⦄ { return 0 };
  (po, pl, qo, ql, co, cl) := call canon_ctx(q, r);
  a := EREC⦃q + ⟪CV.type⟫⦄;
  b := EREC⦃r + ⟪CV.type⟫⦄;
  e := call canon_expr_eq(po, pl, qo, ql, co, cl, 4000000000, a, b);
  return e
}

/-- `canon_rules_eq(po, pl, qo, ql, co, cl, fuel, o, l, o', l')`: two `EREC` rule slices, every
field but the right-hand side compared as it stands, the right-hand sides canonically. -/
-- con-ron: ConRon/Arena/Canon.lean:180-194 ConRon.Arena.canonRulesEq
-- con-ron: CHANGED since 3824c0c8 — `ConRon.Arena.canonRulesEq` is gone upstream; re-check the L code and its proofs, then delete this line
@[no_expose, l_impl ConRon.Arena.canonRulesEq]
def canonRulesEq : FunDecl :=
    lfn (po, pl, qo, ql, co, cl, fuel, o1, l1, o2, l2) locals (e, a, b) {
  if l1 == 0 && l2 == 0 { return 1 };
  if l1 == 0 || l2 == 0 { return 0 };
  e := call rule_eq_but_rhs(o1, o2);
  if e == 0 { return 0 };
  a := EREC⦃o1 + ⟪Rule.rhs⟫⦄;
  b := EREC⦃o2 + ⟪Rule.rhs⟫⦄;
  e := call canon_expr_eq(po, pl, qo, ql, co, cl, fuel, a, b);
  if e == 0 { return 0 };
  e := call canon_rules_eq(po, pl, qo, ql, co, cl, fuel, o1 + ⟪Rule.size⟫, l1 - 1,
    o2 + ⟪Rule.size⟫, l2 - 1);
  return e
}

/-- `ci_canon_defn(p, p')`: two definitions, hints first, then the common data, then the values. -/
-- con-ron: ConRon/Arena/Canon.lean:196-221 ConRon.Arena.IConstantInfo.canonEq
-- con-ron: CHANGED since 3824c0c8 — `ConRon.Arena.IConstantInfo.canonEq` is gone upstream; re-check the L code and its proofs, then delete this line
@[no_expose] def ciCanonDefn : FunDecl := lfn (p, q) locals (e, co, cl, po, pl, qo, ql, a, b) {
  e := call hint_eq(p + ⟪CI.defnHint⟫, q + ⟪CI.defnHint⟫);
  if e == 0 { return 0 };
  e := call cv_canon_eq(p + ⟪CI.cv⟫, q + ⟪CI.cv⟫);
  if e == 0 { return 0 };
  (po, pl, qo, ql, co, cl) := call canon_ctx(p + ⟪CI.cv⟫, q + ⟪CI.cv⟫);
  a := EREC⦃p + ⟪CI.defnValue⟫⦄;
  b := EREC⦃q + ⟪CI.defnValue⟫⦄;
  e := call canon_expr_eq(po, pl, qo, ql, co, cl, 4000000000, a, b);
  return e
}

/-- `ci_canon_rec(p, p')`: two recursors, the two counts and `isK` first, then the common data,
then the rules. -/
-- con-ron: ConRon/Arena/Canon.lean:196-221 ConRon.Arena.IConstantInfo.canonEq
-- con-ron: CHANGED since 3824c0c8 — `ConRon.Arena.IConstantInfo.canonEq` is gone upstream; re-check the L code and its proofs, then delete this line
@[no_expose] def ciCanonRec : FunDecl := lfn (p, q) locals (e, co, cl, po, pl, qo, ql, o1, l1, o2, l2) {
  if EREC⦃p + ⟪CI.recMajor⟫⦄ != EREC⦃q + ⟪CI.recMajor⟫⦄ || EREC⦃p + ⟪CI.recPrefix⟫⦄ != EREC⦃q + ⟪CI.recPrefix⟫⦄ { return 0 };
  e := call b_eq(EREC⦃p + ⟪CI.recIsK⟫⦄, EREC⦃q + ⟪CI.recIsK⟫⦄);
  if e == 0 { return 0 };
  e := call cv_canon_eq(p + ⟪CI.cv⟫, q + ⟪CI.cv⟫);
  if e == 0 { return 0 };
  (po, pl, qo, ql, co, cl) := call canon_ctx(p + ⟪CI.cv⟫, q + ⟪CI.cv⟫);
  o1 := EREC⦃p + ⟪CI.recRulesOff⟫⦄;
  l1 := EREC⦃p + ⟪CI.recRulesLen⟫⦄;
  o2 := EREC⦃q + ⟪CI.recRulesOff⟫⦄;
  l2 := EREC⦃q + ⟪CI.recRulesLen⟫⦄;
  e := call canon_rules_eq(po, pl, qo, ql, co, cl, 4000000000, o1, l1, o2, l2);
  return e
}

/-- `ci_canon_eq(p, p')`: `IConstantInfo.canonEq`, kind by kind (a definition's hints first, a
recursor's two counts first; an inductive's capabilities are not compared). -/
-- con-ron: ConRon/Arena/Canon.lean:196-221 ConRon.Arena.IConstantInfo.canonEq
-- con-ron: CHANGED since 3824c0c8 — `ConRon.Arena.IConstantInfo.canonEq` is gone upstream; re-check the L code and its proofs, then delete this line
@[no_expose, l_impl ConRon.Arena.IConstantInfo.canonEq]
def ciCanonEq : FunDecl := lfn (p, q) locals (k, e) {
  k := EREC⦃p⦄;
  if k != EREC⦃q⦄ { return 0 };
  if 5 < k { abort };
  if k == 1 { e := call ci_canon_defn(p, q); return e };
  if k == 4 {
    if EREC⦃p + ⟪CI.ctorNparams⟫⦄ != EREC⦃q + ⟪CI.ctorNparams⟫⦄ || EREC⦃p + ⟪CI.ctorNfields⟫⦄ != EREC⦃q + ⟪CI.ctorNfields⟫⦄ ||
        EREC⦃p + ⟪CI.ctorInduct⟫⦄ != EREC⦃q + ⟪CI.ctorInduct⟫⦄ {
      return 0 }
  };
  if k == 5 { e := call ci_canon_rec(p, q); return e };
  e := call cv_canon_eq(p + ⟪CI.cv⟫, q + ⟪CI.cv⟫);
  return e
}

/-- `canon_eq_list(o, l, o', l')`: two `IW` slices of constant records, member for member. -/
-- con-ron: ConRon/Arena/Canon.lean:223-230 ConRon.Arena.canonEqList
-- con-ron: CHANGED since 3824c0c8 — `ConRon.Arena.canonEqList` is gone upstream; re-check the L code and its proofs, then delete this line
@[no_expose, l_impl ConRon.Arena.canonEqList]
def canonEqListL : FunDecl := lfn (o1, l1, o2, l2) locals (e, a, b) {
  if l1 == 0 && l2 == 0 { return 1 };
  if l1 == 0 || l2 == 0 { return 0 };
  a := IW.u64[o1];
  b := IW.u64[o2];
  e := call ci_canon_eq(a, b);
  if e == 0 { return 0 };
  e := call canon_eq_list(o1 + 1, l1 - 1, o2 + 1, l2 - 1);
  return e
}

/-! ## The module's program -/

/-- This module's functions. -/
def declArmsCanonFns : Prog :=
  [("er_sl_eq", erSlEq), ("b_eq", bEq), ("cv_eq", cvEq), ("hint_eq", hintEq),
   ("caps_eq", capsEq), ("rule_eq_but_rhs", ruleEqButRhs), ("rules_eq", rulesEq),
   ("ci_eq", ciEq), ("er_sl_at", erSlAt), ("caps_eq_a", capsEqA),
   ("caps_eq_b", capsEqB), ("caps_eq_c", capsEqC), ("rule_eq_a", ruleEqA), ("rule_eq_b", ruleEqB),
   ("ci_eq_rest", ciEqRest), ("canon_ctx", canonCtx),
   ("ci_canon_defn", ciCanonDefn), ("ci_canon_rec", ciCanonRec), ("ci_to_cv", ciToCv),
   ("canon_names_go", canonNamesGo), ("canon_names", canonNames),
   ("canon_name_map", canonNameMap), ("canon_level_eq", canonLevelEq),
   ("canon_level_list_eq", canonLevelListEq), ("canon_levels_eq", canonLevelsEq),
   ("canon_expr_eq", canonExprEq), ("cv_canon_eq", cvCanonEq), ("canon_rules_eq", canonRulesEq),
   ("ci_canon_eq", ciCanonEq), ("canon_eq_list", canonEqListL)]

/-- Functions of master the arms call that lane `induct`'s program does not carry (as stubs here;
the whole program uses the real ones): `intern_succ(u)` (`LevelStore.lean`), `intern_nnum(pre,
i)` (`NNumStore.lean`), `const_e(n)` (`WhnfDelta.lean`, `constE`), `nat_lit_supported(vis)`
(`WhnfDelta.lean`, `natLitSupported`), the core's `lit_shape_ok(p)`, `nat_op_name(n)`. -/
def armsMasterFns : Prog :=
  [("intern_succ", stub 1), ("intern_nnum", stub 2), ("const_e", stub 1),
   ("nat_lit_supported", stub 1), ("lit_shape_ok", stub 1), ("nat_op_name", stub 1)]

/-! ## Runs on stub-free paths -/

/-- An `axiomInfo` record at `q` of `e` (name `7`, the parameter slice at `lo`, two long, type
`ty`), at the layout's words. -/
def armsTestAx (e : Array Word) (q : Nat) (lo ty : Word) : Array Word :=
  e |>.set! q 0 |>.set! (q + (CI.cv + CV.name).toNat) 7 |>.set! (q + (CI.cv + CV.lpsOff).toNat) lo
    |>.set! (q + (CI.cv + CV.lpsLen).toNat) 2 |>.set! (q + (CI.cv + CV.type).toNat) ty

/-- Three constant records in a test memory: `EREC[0‥]` an `axiomInfo` (name `7`, parameters the
slice `[3, 4]` at `100`, type `9`), `EREC[32‥]` the same (its slice at `102`), `EREC[64‥]` one
with type `3`. -/
def armsTestMem : Mem :=
  let e := (Array.replicate 128 (0 : Word))
    |>.set! 100 3 |>.set! 101 4 |>.set! 102 3 |>.set! 103 4
  testMem.putWords EREC (armsTestAx (armsTestAx (armsTestAx e 0 100 9) 32 102 9) 64 100 3)

-- `ci_eq` of two equal axiom records (their parameter slices at different places), and of two
-- that differ in the type.
#guard
  (match run (declArmsCanonFns ++ libFns ++ stubFns ++ masterFns ++ armsMasterFns) 1000 "ci_eq"
      [0, 32] armsTestMem with
   | .ok ([1], _) => true | _ => false) &&
  (match run (declArmsCanonFns ++ libFns ++ stubFns ++ masterFns ++ armsMasterFns) 1000 "ci_eq"
      [0, 64] armsTestMem with
   | .ok ([0], _) => true | _ => false)

end L.Ind
