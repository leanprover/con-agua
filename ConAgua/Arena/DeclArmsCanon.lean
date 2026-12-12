module

public import ConAgua.Arena.IndIface
meta import ConAgua.Arena.IndIface

@[expose] public section

/-!
# `checkDecl`'s one-constant arms in L, part 1: comparisons of constants (lane `decls2`)

`IConstantInfo.toConstantVal`, the derived equalities the arms test (`fe.find? n == some eqA`:
`IConstantInfo`'s `DecidableEq`), on lane `induct`'s conventions (`IndIface.lean`), and the
renaming of level parameters `pinLinkOk` compares under (`param_rename`).

* Constant records and constant values are `EREC` pointers (`decCI`/`decCV`, `EnvRec.lean`).
  A constant's level parameters are an `EREC` slice. Recursor rules stay `EREC` slices of
  `Rule.size`-word records (`decRules`): `rules_eq` takes the `EREC` slice `(off, cnt)`.
* **Equality of decoded records is word equality**, except where the decoder forgets: a `Bool`
  word (`bool?`: any nonzero word is `true`, `b_eq`), the height of a non-regular hint
  (`hint_eq`), the fire slices of a plain rule. Handles compare as words: the stores intern each
  value once (`denoteE`/`denoteN`/`denoteL` injective), so handle equality is value equality.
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
-- con-ron: none — the derived `IRecRule` equality, at `decRules`' decoding
@[no_expose] def ruleEqA : FunDecl := lfn (q, r) locals () {
  if EREC⦃q⦄ != EREC⦃r⦄ { return 0 };
  if EREC⦃q + ⟪Rule.nfields⟫⦄ != EREC⦃r + ⟪Rule.nfields⟫⦄ { return 0 };
  return u64(EREC⦃q + ⟪Rule.fire⟫⦄ == EREC⦃r + ⟪Rule.fire⟫⦄)
}

/-- `rule_eq_b(q, q')`: a nested fire's two slices (levels and pins), a `levels` fire's level
slice; a plain fire has none. -/
-- con-ron: none — the derived `IRecRule` equality, at `decRules`' decoding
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
-- con-ron: none — the derived `IRecRule` equality but the right-hand side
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

/-! ## The renaming of a recursor's level parameters (`pinLinkOk`) -/

/-- **The renaming `pinLinkOk` applies to a parameter**: `Level.subst ps (cs.map .param) (.param n)`
read back on names: the first `i` with `ps[i] = n` gives `cs[i]` (or `n` past `cs`), an unlisted
`n` stays. The twin computes it on read-back levels; `PinListRef.lean` relates the two. -/
def paramRename (ps cs : List ConRon.Arena.NIdx) (n : ConRon.Arena.NIdx) : ConRon.Arena.NIdx :=
  match ps.findIdx? (fun p => p == n) with
  | some i => cs.getD i n
  | none => n

/-- `param_rename(po, pl, co, cl, n)`: `paramRename ps cs n` on two `IW` handle slices. -/
-- con-ron: ConRon/Arena/Basis.lean:116-125 ConRon.Arena.pinLinkOk
@[no_expose] def paramRenameL : FunDecl := lfn (po, pl, co, cl, n) locals (f, i, r) {
  (f, i) := call sl_find(po, pl, n);
  if f == 0 { return n };
  r := call sl_getd(co, cl, i, n);
  return r
}

/-! ## The module's program -/

/-- This module's functions. -/
def declArmsCanonFns : Prog :=
  [("er_sl_eq", erSlEq), ("b_eq", bEq), ("cv_eq", cvEq), ("hint_eq", hintEq),
   ("caps_eq", capsEq), ("rule_eq_but_rhs", ruleEqButRhs), ("rules_eq", rulesEq),
   ("ci_eq", ciEq), ("er_sl_at", erSlAt), ("caps_eq_a", capsEqA),
   ("caps_eq_b", capsEqB), ("caps_eq_c", capsEqC), ("rule_eq_a", ruleEqA), ("rule_eq_b", ruleEqB),
   ("ci_eq_rest", ciEqRest), ("ci_to_cv", ciToCv), ("param_rename", paramRenameL)]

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
