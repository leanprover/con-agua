module

public import ConAgua.Front.Apply
public import ConAgua.Front.ExprIface
public import ConAgua.Front.NatDecBig
public import ConAgua.Front.Preserve
public import ConAgua.Front.Unescape
import ConAgua.Arena.GrindAttr
import ConAgua.Census.Attr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import Std.Tactic.BVDecide.Normalize.Prop
import Std.WP.Tactic
meta import ConAgua.Front.Apply
meta import ConAgua.Front.ExprIface
meta import ConAgua.Arena.ExprMk
meta import ConAgua.Front.NatDec
meta import ConAgua.Front.Preserve
meta import ConAgua.Front.Unescape
meta import ConAgua.Arena.BVarStore
meta import ConAgua.Arena.ConstStore
meta import ConAgua.Arena.LsStore
meta import ConAgua.Arena.SortStore
meta import ConAgua.Arena.GrindAttr
meta import ConAgua.Census.Attr
meta import ConAgua.L.GrindAttr
meta import Std.Tactic.BVDecide.Normalize.Prop
meta import Std.WP.Tactic
import Std.WP.Triple.SpecLemmas

@[expose] public section

/-!
# Expression lines into the stores: `apply_expr`

con-ron's `parseExprEntryD` (`proof/ConRon/Arena/Frontend/ExportC.lean:211`) interns one
expression record and binds its export id. Here the expression id table is `IdTable.lean`'s table
`EID` (66, its sparse overflow array 74), and

* `expr_get(i)`, `expr_fresh(i)`, `expr_put(i, h)`: `StateD.expr` / `StateD.freshExpr` (the twin's
  rejects `undefined expr index`, `expression index … is already bound`) / `IdTable.insert`;
  `expr_get0(i)` aborts with class `0` on an unbound id (the reads of the declaration and
  inductive lines);
* `ls_put(v)`: the universe list whose `[` is at `v`, read again from the input (the traversal of
  `itemsN`), each item a level id looked up in `LID`, the handle words appended to the pool; returns
  the slice `(top, count)`;
* `node_bin(k, a, c)` (`app`/`lam`/`forallE`), `node_let`, `node_proj`, `node_const`, `node_lit`:
  one node from its fields (`ExprIface.lean`'s table), through the derived-range constructors
  `mk_*` (`ConAgua/Arena/ExprMk.lean`) for compound nodes, `intern_*` for leaves;
* `expr_node(pl, a, c, d)`: the dispatch on the kind `pl` (`natVal` through `nat_dec`, `strVal`
  through `str_put_esc`, `byteArrayVal` through `str_put_esc` and `hex_pack`);
* `apply_expr(pl, idx, a, c, d)`: `expr_fresh(idx)`, `expr_node`, the handle `< 2^32`,
  `expr_put(idx, h)`.

The literal nodes (`node_lit`, `node_lit_str`, `node_lit_bytes`, outside the verdict closure) have
generated `Option` models (`litW`, `litStrW`, `litBytesW`); `ls_put`, the other nodes, `expr_node`
and `apply_expr` have one unified model each, refined for both outcomes in `ApplyExprRef.lean`.
-/

set_option experimental.vcgen true

open Std.WP
open scoped Lean.Order
open L.Arena
open L.Scan.Utf8 (byteW)
open L.Scan.Leaves (numEndN)
open L.Front.Fields (rdNatN NONE itemsN itemsN_end itemsN_close itemsN_digit itemsN_noprog
  itemsN_other)
open L.Front.Unescape (strPutEsc strPutEscW strPutEsc_specW)

namespace L.Front

/-! ## `expr_get`, `expr_fresh`, `expr_put` -/

/-- con-ron: ConRon/Arena/Frontend/ExportC.lean:129-134 ConRon.Arena.Frontend.StateD.expr
con-leche: ConLeche/Frontend/IdTable.lean:39-41 ConLeche.Frontend.IdTable.get? -/
@[no_expose] def exprGet : FunDecl := tblGetG EID "esp_find" R_UNDEFINED_EXPR_INDEX

/-- `expr_get` where the twin does not read the expression table at that point (an unbound id
aborts with class `0`).
con-ron: ConRon/Arena/Frontend/ExportC.lean:129-134 ConRon.Arena.Frontend.StateD.expr
con-leche: ConLeche/Frontend/IdTable.lean:39-41 ConLeche.Frontend.IdTable.get? -/
@[no_expose] def exprGet0 : FunDecl := tblGetG EID "esp_find" 0

/-- con-ron: ConRon/Arena/Frontend/ExportC.lean:161-164 ConRon.Arena.Frontend.StateD.freshExpr
con-leche: ConLeche/Frontend/IdTable.lean:56-65 ConLeche.Frontend.IdTable.bound -/
@[no_expose] def exprFresh : FunDecl := tblFreshG EID "esp_find" R_EXPRESSION_INDEX_IS

/-- con-leche: ConLeche/Frontend/IdTable.lean:43-50 ConLeche.Frontend.IdTable.insert -/
@[no_expose] def exprPut : FunDecl := tblPutG EID "esp_find" "esp_put"

/-! ## `ls_put(v)` -/

def lsLoop : Stmt := lblk (v, i, top, cnt, c, e, x, h, pt, pb) {
  while 0 == 0 {
    if len(IN.u8) <= i { CTL.u64[0] := top + cnt; return (top, cnt) };
    c := IN.u8[i];
    if c == 93 { CTL.u64[0] := top + cnt; return (top, cnt) };
    if (48 <= c && c <= 57) || c == 45 {
      e := call num_end(i);
      if e <= i { CTL.u64[0] := top + cnt; return (top, cnt) };
      x := call read_nat(i, e);
      if x == 18446744073709551615 { abort R_LONG_NUMBER };
      h := call level_get(x);
      if len(POOL⟨pt⟩) <= pb + cnt { abort };
      POOL⟨pt⟩[pb + cnt] := h;
      cnt += 1;
      i := e
    } else {
      i += 1
    }
  }
}

/-- con-ron: ConRon/Arena/Frontend/ExportC.lean:193-225 ConRon.Arena.Frontend.parseExprEntryD -/
@[no_expose] def lsPut : FunDecl := lfn (v) locals (i, top, cnt, c, e, x, h, pt, pb) {
  top := CTL.u64[0];
  pt := ⦃top⦄.tier;
  pb := ⦃top⦄.idx;
  if len(POOL⟨pt⟩) < pb { abort };
  i := v + 1;
  ⟪lsLoop⟫;
  return (0, 0)
}

/-- The number of items `ls_put` writes, from `i` with `cnt` written. -/
def lsCntN (b : Array UInt8) (i cnt : Word) : Word :=
  if h : i < UInt64.ofNat b.size then
    if byteW b i = 93 then cnt
    else if (48 ≤ byteW b i ∧ byteW b i ≤ 57) ∨ byteW b i = 45 then
      if hj : i < UInt64.ofNat (numEndN b i.toNat) then
        lsCntN b (UInt64.ofNat (numEndN b i.toNat)) (cnt + 1)
      else cnt
    else lsCntN b (i + 1) cnt
  else cnt
termination_by b.size - i.toNat
decreasing_by
  all_goals
    have := L.Scan.lt_of_lt_ofNat h
    first
      | (rw [UInt64.lt_iff_toNat_lt] at hj; omega)
      | (have := L.Scan.toNat_add_one_of_lt_ofNat h; omega)

section lsArms
variable (b : Array UInt8) (m : Mem) (top i cnt : Word)

theorem lsCntN_end (h : ¬ i < UInt64.ofNat b.size) : lsCntN b i cnt = cnt := by
  rw [lsCntN, dite_eq_right h]
theorem lsCntN_close (h : i < UInt64.ofNat b.size) (hc : byteW b i = 93) : lsCntN b i cnt = cnt := by
  rw [lsCntN, dite_eq_left h, ite_eq_left hc]
theorem lsCntN_digit (h : i < UInt64.ofNat b.size) (hc : byteW b i ≠ 93)
    (hd : (48 ≤ byteW b i ∧ byteW b i ≤ 57) ∨ byteW b i = 45) (he : i < UInt64.ofNat (numEndN b i.toNat)) :
    lsCntN b i cnt = lsCntN b (UInt64.ofNat (numEndN b i.toNat)) (cnt + 1) := by
  rw [lsCntN, dite_eq_left h, ite_eq_right hc, ite_eq_left hd, dite_eq_left he]
theorem lsCntN_noprog (h : i < UInt64.ofNat b.size) (hc : byteW b i ≠ 93)
    (hd : (48 ≤ byteW b i ∧ byteW b i ≤ 57) ∨ byteW b i = 45) (he : ¬ i < UInt64.ofNat (numEndN b i.toNat)) :
    lsCntN b i cnt = cnt := by
  rw [lsCntN, dite_eq_left h, ite_eq_right hc, ite_eq_left hd, dite_eq_right he]
theorem lsCntN_other (h : i < UInt64.ofNat b.size) (hc : byteW b i ≠ 93)
    (hd : ¬ ((48 ≤ byteW b i ∧ byteW b i ≤ 57) ∨ byteW b i = 45)) : lsCntN b i cnt = lsCntN b (i + 1) cnt := by
  rw [lsCntN, dite_eq_left h, ite_eq_right hc, ite_eq_right hd]

end lsArms

grind_pattern [lang_grind] lsCntN_end => lsCntN b i cnt
grind_pattern [lang_grind] lsCntN_close => lsCntN b i cnt, b[i.toNat]
grind_pattern [lang_grind] lsCntN_digit => lsCntN b i cnt, b[i.toNat], numEndN b i.toNat
grind_pattern [lang_grind] lsCntN_noprog => lsCntN b i cnt, b[i.toNat], numEndN b i.toNat
grind_pattern [lang_grind] lsCntN_other => lsCntN b i cnt, b[i.toNat]
/-- The length checks of `node_lit`/`node_lit_str` on a slice `(o, l)` at an address
of a tier: the slice lies below `pcap` (what the stores' `intern_*` need). -/
theorem slice_room (m : Mem) (o l : Word) (hs : pcap m < 2 ^ 64) (ho : o.toNat ≤ pcap m)
    (h1 : ¬ m.len64 (tierA POOL (o >>> 40)) < o - (o >>> 40) <<< 40)
    (h2 : ¬ m.len64 (tierA POOL (o >>> 40)) - (o - (o >>> 40) <<< 40) < l) :
    o.toNat + l.toNat ≤ pcap m := by
  have hp := pcap_eq m hs
  have hsz := pcap_tier m (o >>> 40) hs
  have hsp := tag_split o
  have htr := tag_tier_le o (by omega)
  have hb : (o - (o >>> 40) <<< 40).toNat = (o &&& 1099511627775).toNat := by
    rw [tag_off_toNat, tag_idx_toNat]
  have hlen : (m.len64 (tierA POOL (o >>> 40))).toNat = (m.arr64 (tierA POOL (o >>> 40))).size := by
    simp only [Mem.len64]; exact UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  rw [UInt64.not_lt, UInt64.le_iff_toNat_le, hlen, hb] at h1
  rw [UInt64.not_lt, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _
    (UInt64.le_iff_toNat_le.mpr (by rw [hlen, hb]; exact h1)), hlen, hb] at h2
  omega
grind_pattern [arena_grind] slice_room =>
  m.len64 (tierA POOL (o >>> 40)) - (o - (o >>> 40) <<< 40) < l, pcap m

theorem Keep.pcap {m m' : Mem} (h : Keep m m') : pcap m' = pcap m := pcap_congr (h.2 _) (h.2 _)
grind_pattern [arena_grind] Keep.pcap => Keep m m', pcap m'

theorem natChunksW_top (b : Array UInt8) (m m' : Mem) (c d : Word) (r : List Word)
    (h : natChunksW b m c d = some (r, m')) : r.headD 0 = m.top := by
  unfold natChunksW at h
  split at h
  · cases h
  cases hD : decW b m (rdW (m.arr64 CTL) 0) 0 c d with
  | none => rw [hD] at h; cases h
  | some x =>
    rw [hD, finK_some] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simp [rdW, Mem.top]
theorem natDecW_top (b : Array UInt8) (m m' : Mem) (c d : Word) (r : List Word)
    (h : natDecW b m c d = some (r, m')) : r.headD 0 = m.top := by
  unfold natDecW at h
  split at h
  · split at h
    · rcases hF : callF natDecProg "nat_dec_big" m [c, d] with _ | ⟨r₀, m₀⟩
      · rw [hF, decPair_none] at h; cases h
      rw [hF, decPair_some] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact natDecW_big_top (r := r₀) (m' := m₀) hF
    · rw [decPair_none] at h; cases h
  · rcases hC : natChunksW b m c d with _ | ⟨r₀, m₀⟩
    · rw [hC, decPair_none] at h; cases h
    rw [hC, decPair_some] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact natChunksW_top b m m₀ c d r₀ hC
grind_pattern [arena_grind] natDecW_top => natDecW b m c d, some (r, m')

/-! ## The nodes -/

/-- con-ron: ConRon/Arena/Frontend/ExportC.lean:193-225 ConRon.Arena.Frontend.parseExprEntryD -/
@[no_expose] def nodeBin : FunDecl := lfn (k, a, c) locals (f, x, h) {
  f := call expr_get(a);
  x := call expr_get(c);
  if k == 10 {
    h := call mk_app(f, x)
  } else if k == 11 {
    h := call mk_lam(f, x)
  } else {
    h := call mk_forall(f, x)
  };
  return h
}

/-- con-ron: ConRon/Arena/Frontend/ExportC.lean:193-225 ConRon.Arena.Frontend.parseExprEntryD -/
@[no_expose] def nodeLet : FunDecl := lfn (a, c, d) locals (t, v, x, h) {
  t := call expr_get(a);
  v := call expr_get(c);
  x := call expr_get(d);
  h := call mk_let(t, v, x);
  return h
}

/-- con-ron: ConRon/Arena/Frontend/ExportC.lean:193-225 ConRon.Arena.Frontend.parseExprEntryD -/
@[no_expose] def nodeProj : FunDecl := lfn (a, c, d) locals (n, e, h) {
  if c == 18446744073709551615 { abort R_LONG_NUMBER };
  n := call name_get(a);
  e := call expr_get(d);
  h := call mk_proj(n, c, e);
  return h
}

/-- con-ron: ConRon/Arena/Frontend/ExportC.lean:193-225 ConRon.Arena.Frontend.parseExprEntryD -/
@[no_expose] def nodeConst : FunDecl := lfn (a, c) locals (n, o, l, g, h) {
  n := call name_get(a);
  (o, l) := call ls_put(c);
  g := call intern_ls(o, l);
  if g >= 4294967296 { abort };
  h := call intern_const(n, g);
  return h
}

/-- con-ron: ConRon/Arena/Frontend/ExportC.lean:193-225 ConRon.Arena.Frontend.parseExprEntryD -/
@[no_expose] def nodeLit : FunDecl := lfn (c, d) locals (o, l, h) {
  (o, l) := call nat_dec(c, d);
  if len(POOL⟨⦃o⦄.tier⟩) < o - ⦃o⦄.base { abort };
  if len(POOL⟨⦃o⦄.tier⟩) - (o - ⦃o⦄.base) < l { abort };
  h := call intern_lit(o, l);
  return h
}

/-! ## `node_lit_str`: a string literal's body, unescaped into the pool and interned

Shares the pattern of a `str` name line (`apply_str`, `Line.lean`): `str_put_esc` decodes the
body `[c, d)` into the pool at the old top, then `intern_lit_str` hash-conses the slice. A `c`
of `0` aborts (as `apply_str`'s), the sentinel for "no body". -/

/-- con-ron: ConRon/Arena/Frontend/ExportC.lean:193-225 ConRon.Arena.Frontend.parseExprEntryD -/
@[no_expose] def nodeLitStr : FunDecl := lfn (c, d) locals (o, l, h) {
  if c == 0 { abort };
  (o, l) := call str_put_esc(c, d);
  if len(POOL⟨⦃o⦄.tier⟩) < o - ⦃o⦄.base { abort };
  if len(POOL⟨⦃o⦄.tier⟩) - (o - ⦃o⦄.base) < l { abort };
  h := call intern_lit_str(o, l);
  return h
}

/-! ## `node_lit_bytes`: a byte array literal's body, decoded into the pool and interned

The body `[c, d)` is unescaped into the pool at the old top as a string literal's is (`str_put_esc`:
con-leche's `scanString` decodes the string first), then `hex_pack(o, l)` packs the pairs of
lowercase hexadecimal digits in place (con-leche's `hexPairs?` over the string's UTF-8 bytes; Stage B
has checked that they are such pairs), sets the top after the `l / 2` bytes, and
`intern_lit_bytes` hash-conses the slice. -/

def hexPackLoop : Stmt := lblk (o, l, i, x, y, pt, pb) {
  while i < l && i + 1 < l {
    x := POOL⦃o + i⦄;
    y := POOL⦃o + i + 1⦄;
    if 57 < x { x := x - 87 } else { x := x - 48 };
    if 57 < y { y := y - 87 } else { y := y - 48 };
    POOL⟨pt⟩[pb + (i >> 1)] := (x << 4) + y;
    i := i + 2
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:855-859 ConLeche.Frontend.hexDigitValue?
con-leche: ConLeche/Frontend/Scan/Scanner.lean:861-869 ConLeche.Frontend.hexPairs? -/
@[no_expose] def hexPack : FunDecl := lfn (o, l) locals (i, x, y, pt, pb) {
  pt := ⦃o⦄.tier;
  pb := ⦃o⦄.idx;
  ⟪hexPackLoop⟫;
  CTL.u64[0] := o + (l >> 1);
  return (o, l >> 1)
}

/-- con-ron: ConRon/Arena/Frontend/ExportC.lean:193-225 ConRon.Arena.Frontend.parseExprEntryD -/
@[no_expose] def nodeLitBytes : FunDecl := lfn (c, d) locals (o, l, h) {
  if c == 0 { abort };
  (o, l) := call str_put_esc(c, d);
  (o, l) := call hex_pack(o, l);
  if len(POOL⟨⦃o⦄.tier⟩) < o - ⦃o⦄.base { abort };
  if len(POOL⟨⦃o⦄.tier⟩) - (o - ⦃o⦄.base) < l { abort };
  h := call intern_lit_bytes(o, l);
  return h
}

/-- A lowercase hexadecimal digit's value (`hex_pack`'s; any other word is not read). -/
def hexD (x : Word) : Word := if 57 < x then x - 87 else x - 48

/-- **The model of `hex_pack`'s loop** from the digit `i`: the pair `(i, i + 1)` read at the tagged
addresses `o + i`, `o + i + 1`, its byte written at index `⦃o⦄.idx + i / 2` of `o`'s tier. -/
def packW (m : Mem) (o l i : Word) : Mem :=
  if i < l ∧ i + 1 < l then
    packW (m.set64 (tierA POOL (o >>> 40)) ((o &&& (1099511627775 : Word)) + (i >>> (1 : Word)))
      ((hexD (prd m (o + i)) <<< (4 : Word)) + hexD (prd m (o + i + 1)))) o l (i + 2)
  else m
termination_by l.toNat - i.toNat
decreasing_by
  obtain ⟨h0, h1⟩ := ‹i < l ∧ i + 1 < l›
  rw [UInt64.lt_iff_toNat_lt] at h0 h1
  have := l.toNat_lt
  have h2 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  have : (i + 2).toNat = i.toNat + 2 := by rw [UInt64.toNat_add]; simp; omega
  omega

section
variable (m m' : Mem) (o l i i' : Word)
theorem packW_stop (h : ¬ (i < l ∧ i + 1 < l)) : packW m o l i = m := by
  rw [packW, ite_eq_right h]
theorem packW_step (k k' : Nat) (h : i < l ∧ i + 1 < l) (hk : k = ((o + i) &&& 1099511627775).toNat)
    (hks : k < (m.arr64 (tierA POOL ((o + i) >>> 40))).size)
    (hk' : k' = ((o + i + 1) &&& 1099511627775).toNat)
    (hks' : k' < (m.arr64 (tierA POOL ((o + i + 1) >>> 40))).size)
    (hi' : i' = i + 2)
    (hm' : m' = m.set64 (tierA POOL (o >>> 40)) ((o &&& (1099511627775 : Word)) + (i >>> (1 : Word)))
      ((hexD (m.arr64 (tierA POOL ((o + i) >>> 40)))[k] <<< (4 : Word)) +
        hexD (m.arr64 (tierA POOL ((o + i + 1) >>> 40)))[k'])) :
    packW m o l i = packW m' o l i' := by
  subst hi' hm' hk hk'
  rw [prd_ld m (o + i) hks, prd_ld m (o + i + 1) hks', packW, ite_eq_left h]
end
grind_pattern [arena_grind] packW_stop => packW m o l i
grind_pattern [arena_grind] packW_step => packW m o l i, (m.arr64 (tierA POOL ((o + i) >>> 40)))[k],
  (m.arr64 (tierA POOL ((o + i + 1) >>> 40)))[k'], packW m' o l i'

attribute [local lang_grind] hexD in
theorem hexPackLoop_spec (p : Prog) (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.loc 5 = s.loc 0 >>> 40 ∧ s.loc 6 = s.loc 0 &&& 1099511627775⦄
    exec p n hexPackLoop
    ⦃fun r s' => r = .normal ∧ s'.loc 0 = s₀.loc 0 ∧ s'.loc 1 = s₀.loc 1 ∧
      s'.mem = packW s₀.mem (s₀.loc 0) (s₀.loc 1) (s₀.loc 2); ⊤⦄ := by
  induction n generalizing s₀ with
  | zero => vcgen [exec] <;> grind
  | succ n ih =>
    rw [exec, step_while (w := hexPackLoop) rfl]
    sym only [lang_grind, arena_grind] =>
      vcgen [step, evalE, evalC, evalArgs, setLoc, ld64, st64, ih] <;> finish [hexD]

theorem hexPack_spec (p : Prog) (hp : p.lookup "hex_pack" = some hexPack) (n : Nat) (s₀ : St)
    (o l : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "hex_pack" [o, l]
    ⦃fun r s' => LocEq s' s₀ ∧ r = [o, l >>> 1] ∧
      s'.mem = (packW s₀.mem o l 0).set64 CTL 0 (o + (l >>> 1)); ⊤⦄ := by
  rw [invoke_eq _ hp]
  simp only [callFn, hexPack]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, arena_grind] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, st64,
        fun s₀ => Triple.step_exec (hexPackLoop_spec p (n + 1) s₀)] <;> finish

/-! ## `expr_node`, `apply_expr` -/

/-- con-ron: ConRon/Arena/Frontend/ExportC.lean:193-225 ConRon.Arena.Frontend.parseExprEntryD -/
@[no_expose] def exprNode : FunDecl := lfn (pl, a, c, d) locals (u, h) {
  if pl == 8 {
    if a == 18446744073709551615 { abort R_LONG_NUMBER };
    h := call intern_bvar(a);
    return h
  };
  if pl == 9 {
    u := call level_get(a);
    h := call intern_sort(u);
    return h
  };
  if pl == 10 || pl == 11 || pl == 12 {
    h := call node_bin(pl, a, c);
    return h
  };
  if pl == 13 { h := call node_let(a, c, d); return h };
  if pl == 14 { h := call node_proj(a, c, d); return h };
  if pl == 15 { h := call node_const(a, c); return h };
  if pl == 16 { h := call node_lit(c, d); return h };
  if pl == 17 { h := call node_lit_str(c, d); return h };
  if pl == 19 { h := call node_lit_bytes(c, d); return h };
  abort
}

/-- con-ron: ConRon/Arena/Frontend/ExportC.lean:193-225 ConRon.Arena.Frontend.parseExprEntryD -/
@[no_expose, l_impl ConRon.Arena.Frontend.parseExprEntryD]
def applyExpr : FunDecl := lfn (pl, idx, a, c, d) locals (z, h) {
  z := call expr_fresh(idx);
  h := call expr_node(pl, a, c, d);
  if h >= 4294967296 { abort };
  z := call expr_put(idx, h);
  return 0
}

/-! ## The program -/

/-- The expression functions with everything they call, on top of `frontProg`. -/
def exprProg : Prog := frontProg ++
  [("skip_digits", L.Scan.Leaves.skipDigits), ("num_end", L.Scan.Leaves.numEnd),
   ("read_nat", L.Front.Fields.readNat), ("der_b", derB),
   ("app_find", appFind), ("app_push", appPush), ("intern_app", internApp), ("mk_app", mkApp),
   ("lam_find", lamFind), ("lam_push", lamPush), ("intern_lam", internLamL), ("mk_lam", mkLam),
   ("forall_find", forallFind), ("forall_push", forallPush), ("intern_forall", internForallL),
   ("mk_forall", mkForall),
   ("letE_find", letFind), ("letE_push", letPush), ("intern_letE", internLet), ("mk_let", mkLet),
   ("proj_find", projFind), ("proj_push", projPush), ("intern_proj", internProj),
   ("mk_proj", mkProj),
   ("bvar_find", bvarFind), ("bvar_push", bvarPush), ("intern_bvar", internBVar),
   ("sort_find", sortFind), ("sort_push", sortPush), ("intern_sort", internSort),
   ("const_find", constFind), ("const_push", constPush), ("intern_const", internConst),
   ("ls_match", lsMatch), ("ls_find", lsFind), ("ls_push", lsPush), ("intern_ls", internLs),
   ("lit_match", litMatch), ("lit_find", litFind), ("lit_push", litPush), ("intern_lit", internLit),
   ("lit_match_str", litMatchStr), ("lit_find_str", litFindStr), ("lit_push_str", litPushStr),
   ("intern_lit_str", internLitStr),
   ("lit_match_bytes", litMatchBytes), ("lit_find_bytes", litFindBytes), ("lit_push_bytes", litPushBytes),
   ("intern_lit_bytes", internLitBytes),
   ("esp_find", memoFindG (spS EID)), ("esp_put", memoPutG (spS EID)),
   ("expr_get", exprGet), ("expr_get0", exprGet0), ("expr_fresh", exprFresh), ("expr_put", exprPut), ("ls_put", lsPut), ("node_bin", nodeBin),
   ("node_let", nodeLet), ("node_proj", nodeProj), ("node_const", nodeConst),
   ("node_lit", nodeLit), ("node_lit_str", nodeLitStr), ("hex_pack", hexPack),
   ("node_lit_bytes", nodeLitBytes), ("expr_node", exprNode),
   ("apply_expr", applyExpr)] ++ natDecProg ++
  [("byte_in", L.Scan.Str.byteIn), ("hex_val", L.Scan.Str.hexVal), ("hex4", L.Scan.Str.hex4),
   ("esc_sur", L.Front.Unescape.escSur),
   ("esc_one", L.Front.Unescape.escOne), ("utf8_put", L.Front.Unescape.utf8Put),
   ("str_put_esc", L.Front.Unescape.strPutEsc)]

/-- Every word array of the front end's layout (`POOL`‥`Front.EIDS`) 128 words (all zero), the input `[0, 1]`. -/
def exprMem : Mem :=
  (Mem.ofWords (ArrTable.zeroWords (checkerArrays.filter (·.id ≤ Front.EIDS)) fun _ => 128)).putBytes IN "[0, 1]5".toUTF8.data

/-- Run the calls in turn; the results. -/
def exprRuns (m : Mem) : List (FnName × List Word) → Option (List (List Word))
  | [] => some []
  | (f, vs) :: xs => match run exprProg 400 f vs m with
    | .ok (r, m') => (exprRuns m' xs).map (r :: ·)
    | .error _ => none

/- Level 1 = `succ zero`; expressions `sort 0` (0), `bvar 0` (1), `app 1 0` (2), `lam 0 1` (3),
`forallE 0 1` (4), `letE 0 2 1` (5), `proj 0 7 1` (6), `const 0 [0, 1]` (7), `natVal 5` (8),
`natVal 0` (9), `app 1 0` again (10, the same node as 2); then the handles of 0‥10. -/
#guard exprRuns exprMem
  [("front_init", []), ("apply_level", [1, 1, 0, 0]),
   ("apply_expr", [9, 0, 0, 0, 0]), ("apply_expr", [8, 1, 0, 0, 0]),
   ("apply_expr", [10, 2, 1, 0, 0]), ("apply_expr", [11, 3, 0, 1, 0]),
   ("apply_expr", [12, 4, 0, 1, 0]), ("apply_expr", [13, 5, 0, 2, 1]),
   ("apply_expr", [14, 6, 0, 7, 1]), ("apply_expr", [15, 7, 0, 0, 0]),
   ("apply_expr", [16, 8, 0, 6, 7]), ("apply_expr", [16, 9, 0, 1, 2]),
   ("apply_expr", [10, 10, 1, 0, 0]),
   ("expr_get", [0]), ("expr_get", [1]), ("expr_get", [2]), ("expr_get", [3]),
   ("expr_get", [4]), ("expr_get", [5]), ("expr_get", [6]), ("expr_get", [7]),
   ("expr_get", [8]), ("expr_get", [9]), ("expr_get", [10])] ==
  some [[0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0],
    [0x08000000], [0], [0x40000000], [0x14000000], [0x18000000], [0x1C000000], [0x24000000],
    [0x0C000000], [0x20000000], [0x20000001], [0x40000000]]

/- A rebound id aborts; an unbound child aborts; a `strVal` aborts. -/
#guard (exprRuns exprMem [("front_init", []), ("apply_expr", [8, 0, 0, 0, 0]),
  ("apply_expr", [8, 0, 1, 0, 0])]).isNone
#guard (exprRuns exprMem [("front_init", []), ("apply_expr", [10, 0, 1, 2, 0])]).isNone
#guard (exprRuns exprMem [("front_init", []), ("apply_expr", [17, 0, 0, 0, 0])]).isNone

/-- Input `"ab""cd"`: two quoted strings, no escapes. -/
def exprStrMem : Mem :=
  (Mem.ofWords (ArrTable.zeroWords (checkerArrays.filter (·.id ≤ Front.EIDS)) fun _ => 128)).putBytes IN "\"ab\"\"cd\"".toUTF8.data

/- `"ab"` interned twice (the same handle, `0x20000000`), `"cd"` a different one (`0x20000001`). -/
#guard exprRuns exprStrMem
  [("front_init", []), ("apply_expr", [17, 0, 0, 1, 3]), ("apply_expr", [17, 1, 0, 1, 3]),
   ("apply_expr", [17, 2, 0, 5, 7]),
   ("expr_get", [0]), ("expr_get", [1]), ("expr_get", [2])] ==
  some [[0], [0], [0], [0], [0x20000000], [0x20000000], [0x20000001]]

/-! ## The specs -/

/-- Every function the expression functions call, at its name in `p`. -/
structure ExprLookups (p : Prog) : Prop where
  front : FrontLookups p
  skip_digits : p.lookup "skip_digits" = some L.Scan.Leaves.skipDigits
  num_end : p.lookup "num_end" = some L.Scan.Leaves.numEnd
  read_nat : p.lookup "read_nat" = some L.Front.Fields.readNat
  der_b : p.lookup "der_b" = some derB
  app_find : p.lookup "app_find" = some appFind
  app_push : p.lookup "app_push" = some appPush
  intern_app : p.lookup "intern_app" = some internApp
  mk_app : p.lookup "mk_app" = some mkApp
  lam_find : p.lookup "lam_find" = some lamFind
  lam_push : p.lookup "lam_push" = some lamPush
  intern_lam : p.lookup "intern_lam" = some internLamL
  mk_lam : p.lookup "mk_lam" = some mkLam
  forall_find : p.lookup "forall_find" = some forallFind
  forall_push : p.lookup "forall_push" = some forallPush
  intern_forall : p.lookup "intern_forall" = some internForallL
  mk_forall : p.lookup "mk_forall" = some mkForall
  letE_find : p.lookup "letE_find" = some letFind
  letE_push : p.lookup "letE_push" = some letPush
  intern_letE : p.lookup "intern_letE" = some internLet
  mk_let : p.lookup "mk_let" = some mkLet
  proj_find : p.lookup "proj_find" = some projFind
  proj_push : p.lookup "proj_push" = some projPush
  intern_proj : p.lookup "intern_proj" = some internProj
  mk_proj : p.lookup "mk_proj" = some mkProj
  bvar_find : p.lookup "bvar_find" = some bvarFind
  bvar_push : p.lookup "bvar_push" = some bvarPush
  intern_bvar : p.lookup "intern_bvar" = some internBVar
  sort_find : p.lookup "sort_find" = some sortFind
  sort_push : p.lookup "sort_push" = some sortPush
  intern_sort : p.lookup "intern_sort" = some internSort
  const_find : p.lookup "const_find" = some constFind
  const_push : p.lookup "const_push" = some constPush
  intern_const : p.lookup "intern_const" = some internConst
  ls_match : p.lookup "ls_match" = some lsMatch
  ls_find : p.lookup "ls_find" = some lsFind
  ls_push : p.lookup "ls_push" = some lsPush
  intern_ls : p.lookup "intern_ls" = some internLs
  lit_match : p.lookup "lit_match" = some litMatch
  lit_find : p.lookup "lit_find" = some litFind
  lit_push : p.lookup "lit_push" = some litPush
  intern_lit : p.lookup "intern_lit" = some internLit
  lit_match_str : p.lookup "lit_match_str" = some litMatchStr
  lit_find_str : p.lookup "lit_find_str" = some litFindStr
  lit_push_str : p.lookup "lit_push_str" = some litPushStr
  intern_lit_str : p.lookup "intern_lit_str" = some internLitStr
  lit_match_bytes : p.lookup "lit_match_bytes" = some litMatchBytes
  lit_find_bytes : p.lookup "lit_find_bytes" = some litFindBytes
  lit_push_bytes : p.lookup "lit_push_bytes" = some litPushBytes
  intern_lit_bytes : p.lookup "intern_lit_bytes" = some internLitBytes
  expr_get : p.lookup "expr_get" = some exprGet
  expr_get0 : p.lookup "expr_get0" = some exprGet0
  expr_fresh : p.lookup "expr_fresh" = some exprFresh
  esp_find : p.lookup "esp_find" = some (memoFindG (spS EID))
  esp_put : p.lookup "esp_put" = some (memoPutG (spS EID))
  expr_put : p.lookup "expr_put" = some exprPut
  ls_put : p.lookup "ls_put" = some lsPut
  node_bin : p.lookup "node_bin" = some nodeBin
  node_let : p.lookup "node_let" = some nodeLet
  node_proj : p.lookup "node_proj" = some nodeProj
  node_const : p.lookup "node_const" = some nodeConst
  node_lit : p.lookup "node_lit" = some nodeLit
  node_lit_str : p.lookup "node_lit_str" = some nodeLitStr
  hex_pack : p.lookup "hex_pack" = some hexPack
  node_lit_bytes : p.lookup "node_lit_bytes" = some nodeLitBytes
  expr_node : p.lookup "expr_node" = some exprNode
  apply_expr : p.lookup "apply_expr" = some applyExpr
  dec_chunk : p.lookup "dec_chunk" = some decChunk
  nat_mad : p.lookup "nat_mad" = some natMad
  nat_dec : p.lookup "nat_dec" = some natDec
  dec_agree : ∀ g ∈ natDecFns, p.lookup g = natDecProg.lookup g
  no_st8 : p.noSt8 = true

section specs
variable (p : Prog) (hE : ExprLookups p)
include hE

theorem exprGet_spec (n : Nat) (s₀ : St) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "expr_get" [i]
    ⦃fun r s' => s' = s₀ ∧ tblOK s₀.mem EID i = true ∧ r = [tblW s₀.mem EID i]; ⊤⦄ :=
  tblGetG_spec p EID "esp_find" hE.esp_find _ _ hE.expr_get n s₀ i

theorem exprGet0_spec (n : Nat) (s₀ : St) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "expr_get0" [i]
    ⦃fun r s' => s' = s₀ ∧ tblOK s₀.mem EID i = true ∧ r = [tblW s₀.mem EID i]; ⊤⦄ :=
  tblGetG_spec p EID "esp_find" hE.esp_find _ _ hE.expr_get0 n s₀ i

theorem exprPut_spec (n : Nat) (s₀ : St) (i h : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "expr_put" [i, h]
    ⦃fun _ s' => LocEq s' s₀ ∧ tblPutW s₀.mem EID i h = some s'.mem; ⊤⦄ :=
  tblPutG_spec p EID "esp_find" "esp_put" hE.esp_find hE.esp_put _ hE.expr_put n s₀ i h

end specs

/-- **`node_lit`** (generated): `litW`, the decimal digits `[c, d)` into the pool, interned. -/
l_model nodeLit_spec (p : Prog) (hE : ExprLookups p) (b : Array UInt8)
  fns [hE.node_lit ↦ litW]
  specs [natDec_specW p b hE.nat_dec hE.dec_agree n,
    internLit_spec p hE.front.lit_hash hE.front.limbs_eq hE.lit_match hE.lit_find hE.lit_push
      hE.intern_lit n]
  pre [s₀.mem.arr8 IN = b ∧ pcap s₀.mem < 2 ^ 63 ∧ s₀.mem.top.toNat ≤ pcap s₀.mem]
  keep [hE.no_st8]
  grind [arena_grind] finish [Keep.size]

theorem litK_intern {b : Array UInt8} {r : List Word} {m₁ m' : Mem} {w : Word}
    (h : litW.k_nat_dec b (some (r, m₁)) = some (w, m')) :
    internW m₁ (r.headD 0) (r.tail.headD 0) = some (w, m') := by
  simp only [litW.k_nat_dec] at h
  split at h
  · cases h
  split at h
  · cases h
  exact h

/-- **`node_lit_str`** (generated): `litStrW`, the string body `[c, d)` unescaped into the pool
(`str_put_esc`, its slice at the old top) and interned. -/
l_model nodeLitStr_spec (p : Prog) (hE : ExprLookups p) (b : Array UInt8)
    (hpb : p.lookup "byte_in" = some L.Scan.Str.byteIn)
    (hph : p.lookup "hex_val" = some L.Scan.Str.hexVal)
    (hp4 : p.lookup "hex4" = some L.Scan.Str.hex4)
    (hpsu : p.lookup "esc_sur" = some L.Front.Unescape.escSur)
    (hpo : p.lookup "esc_one" = some L.Front.Unescape.escOne)
    (hpu : p.lookup "utf8_put" = some L.Front.Unescape.utf8Put)
    (hpe : p.lookup "str_put_esc" = some strPutEsc)
  fns [hE.node_lit_str ↦ litStrW]
  specs [strPutEsc_specW p b hpb hph hp4 hpsu hpo hpu hpe n,
    internLitStr_spec p hE.front.lit_hash hE.front.limbs_eq hE.lit_match_str hE.lit_find_str
      hE.lit_push_str hE.intern_lit_str n]
  pre [s₀.mem.arr8 IN = b ∧ pcap s₀.mem < 2 ^ 63 ∧ s₀.mem.top.toNat ≤ pcap s₀.mem]
  keep [hE.no_st8]
  grind [arena_grind] finish [Keep.size]

/-- **`node_lit_bytes`** (generated): `litBytesW`, the body `[c, d)` unescaped into the pool
(`str_put_esc`), its hexadecimal pairs packed in place (`hex_pack`), the slice interned. -/
l_model nodeLitBytes_spec (p : Prog) (hE : ExprLookups p) (b : Array UInt8)
    (hpb : p.lookup "byte_in" = some L.Scan.Str.byteIn)
    (hph : p.lookup "hex_val" = some L.Scan.Str.hexVal)
    (hp4 : p.lookup "hex4" = some L.Scan.Str.hex4)
    (hpsu : p.lookup "esc_sur" = some L.Front.Unescape.escSur)
    (hpo : p.lookup "esc_one" = some L.Front.Unescape.escOne)
    (hpu : p.lookup "utf8_put" = some L.Front.Unescape.utf8Put)
    (hpe : p.lookup "str_put_esc" = some strPutEsc)
  fns [hE.node_lit_bytes ↦ litBytesW]
  specs [strPutEsc_specW p b hpb hph hp4 hpsu hpo hpu hpe n, hexPack_spec p hE.hex_pack n,
    internLitBytes_spec p hE.front.lit_hash hE.front.limbs_eq hE.lit_match_bytes hE.lit_find_bytes
      hE.lit_push_bytes hE.intern_lit_bytes n]
  pre [s₀.mem.arr8 IN = b ∧ pcap s₀.mem < 2 ^ 63 ∧ s₀.mem.top.toNat ≤ pcap s₀.mem]
  keep [hE.no_st8]
  grind [arena_grind] finish [Keep.size]

end L.Front
