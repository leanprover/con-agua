module

import ConAgua.L.VcSubst
meta import ConAgua.L.Semantics
meta import ConAgua.Scan.Str
meta import ConAgua.Scan.EscSpec
public import ConAgua.Scan.EscLink
import ConAgua.Census.Attr
import ConAgua.L.GrindAttr
import Std.WP.Tactic
import Std.WP.Triple.SpecLemmas

@[expose] public section

/-!
# The scanner's slow paths: `esc_eq`, `esc_digits`, `esc_hex`, `key_slow`

When a key, a `binderInfo`/`hints` spelling or a quoted natural number holds an escape,
con-leche decodes the string (`unescapeGo`) and looks the text up (`ConAgua.Scan.EscSpec`). The L
code does not decode into memory: it walks the body one decoded character at a time and compares
on the fly.

* `esc_next(j, e)`: the character at `j` of the body `[_, e)` and where the next one starts, or
  `(256, 0)` when it is not ASCII (a raw byte `≥ 0x80`, a `\u` escape of a value `≥ 0x80`,
  surrogates included) or not an escape at all. Every text the slow paths compare with is ASCII,
  so the walk can stop there (`ConAgua.Scan.EscLink`).
* `esc_eq(j, e, o, n)`: `1` if the body `[j, e)` decodes to the slice `(o, n)` of `ESCW`, else
  `0`.
* `esc_digits(j, e)`: `1` if the body decodes to a non-empty string of decimal digits, else `0`.
* `esc_hex(j, e)`: `1` if the body decodes to pairs of lowercase hexadecimal digits (a
  `byteArrayVal` literal, `hexValue?`), else `0`.
* `key_slow(i, ke)`: the key code of the key whose quotes are at `i` and `ke` (`0`: unknown), by
  `esc_eq` against each of con-leche's 71 spellings (`escKeyLen`, in `keyTable`'s order).

The models (`escNextN`, `escEqW`, `escDigW`, `escHexW`, `keySlowW`) compute with words, as the L code does;
`ConAgua.Scan.EscLink` proves them equal to con-leche's slow paths.
-/

set_option experimental.vcgen true

open Std.WP
open scoped Lean.Order

namespace L.Scan.Esc

open L.Scan.Str (byteE hex4N hexValN byteIn hexVal hex4)

/-! ## The L code -/

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:760-809 ConLeche.Frontend.unescapeGo -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:729-740 ConLeche.Frontend.escChar
@[no_expose, l_impl ConLeche.Frontend.unescapeGo ConLeche.Frontend.escChar]
def escNext : FunDecl := lfn (j, e) locals (c, d, ok, v) {
  c := call byte_in(j, e);
  if c != 92 {
    if 128 <= c { return (256, 0) };
    return (c, j + 1)
  };
  d := call byte_in(j + 1, e);
  if d == 34 || d == 92 || d == 47 { return (d, j + 2) };
  if d == 98 { return (8, j + 2) };
  if d == 102 { return (12, j + 2) };
  if d == 110 { return (10, j + 2) };
  if d == 114 { return (13, j + 2) };
  if d == 116 { return (9, j + 2) };
  if d != 117 { return (256, 0) };
  (ok, v) := call hex4(j + 2, e);
  if ok == 0 || 128 <= v { return (256, 0) };
  return (v, j + 6)
}

def escEqLoop : Stmt := lblk (j, e, o, n, k, c, d) {
  while j < e {
    (c, d) := call esc_next(j, e);
    if c == 256 { return 0 };
    if d <= j { return 0 };
    if n <= k { return 0 };
    if c != ESCW.c8[o + k] { return 0 };
    j := d;
    k += 1
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:760-809 ConLeche.Frontend.unescapeGo -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:886-892 ConLeche.Frontend.BinderInfoRec.ofString?
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:960-964 ConLeche.Frontend.HintsRec.ofString?
@[no_expose, l_impl ConLeche.Frontend.unescapeGo ConLeche.Frontend.BinderInfoRec.ofString?
  ConLeche.Frontend.HintsRec.ofString?]
def escEq : FunDecl := lfn (j, e, o, n) locals (k, c, d) {
  ⟪escEqLoop⟫;
  if k == n { return 1 };
  return 0
}

def escDigitsLoop : Stmt := lblk (j, e, k, c, d) {
  while j < e {
    (c, d) := call esc_next(j, e);
    if c == 256 { return 0 };
    if d <= j { return 0 };
    if c < 48 || 57 < c { return 0 };
    j := d;
    k := 1
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:760-809 ConLeche.Frontend.unescapeGo -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:833-838 ConLeche.Frontend.decimalValue?
@[no_expose, l_impl ConLeche.Frontend.unescapeGo ConLeche.Frontend.decimalValue?]
def escDigits : FunDecl := lfn (j, e) locals (k, c, d) {
  ⟪escDigitsLoop⟫;
  return k
}

def escHexLoop : Stmt := lblk (j, e, k, c, d) {
  while j < e {
    (c, d) := call esc_next(j, e);
    if c == 256 { return 0 };
    if d <= j { return 0 };
    if c < 48 || (57 < c && c < 97) || 102 < c { return 0 };
    j := d;
    k := 1 - k
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:760-809 ConLeche.Frontend.unescapeGo -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:855-859 ConLeche.Frontend.hexDigitValue?
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:861-869 ConLeche.Frontend.hexPairs?
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:871-874 ConLeche.Frontend.hexValue?
@[no_expose, l_impl ConLeche.Frontend.unescapeGo ConLeche.Frontend.hexDigitValue?
  ConLeche.Frontend.hexPairs? ConLeche.Frontend.hexValue?]
def escHex : FunDecl := lfn (j, e) locals (k, c, d) {
  ⟪escHexLoop⟫;
  if k == 0 { return 1 };
  return 0
}

def keySlowLoop : Stmt := lblk (i, ke, t, off, l, m) {
  while t < 71 {
    l := escKeyLen.c8[t];
    m := call esc_eq(i + 1, ke, off, l);
    if m != 0 { return t + 1 };
    off += l;
    t += 1
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:910-920 ConLeche.Frontend.keyOfMember -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:244-248 ConLeche.Frontend.Key.ofString
@[no_expose, l_impl ConLeche.Frontend.keyOfMember ConLeche.Frontend.Key.ofString]
def keySlow : FunDecl := lfn (i, ke) locals (t, off, l, m) {
  ⟪keySlowLoop⟫;
  return 0
}

/-! ## The models, one guarded equation per arm -/


section eqW
variable (b : Array UInt8) (e o n j k : Word)

theorem escEqW_end (h : ¬ j < e) : escEqW b e o n j k = if k = n then 1 else 0 := by
  rw [escEqW, ite_eq_right h]
theorem escEqW_bad (h : j < e) (h1 : (escNextN b e j).1 = 256) : escEqW b e o n j k = 0 := by
  rw [escEqW, ite_eq_left h, ite_eq_left h1]
theorem escEqW_stuck (h : j < e) (h1 : (escNextN b e j).1 ≠ 256) (h2 : (escNextN b e j).2 ≤ j) :
    escEqW b e o n j k = 0 := by
  rw [escEqW, ite_eq_left h, ite_eq_right h1, ite_eq_left h2]
theorem escEqW_full (h : j < e) (h1 : (escNextN b e j).1 ≠ 256) (h2 : ¬ (escNextN b e j).2 ≤ j)
    (h3 : n ≤ k) : escEqW b e o n j k = 0 := by
  rw [escEqW, ite_eq_left h, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
theorem escEqW_miss (h : j < e)
    (h1 : (escNextN b e j).1 ≠ 256) (h2 : ¬ (escNextN b e j).2 ≤ j) (h3 : ¬ n ≤ k)
    (h4 : (escNextN b e j).1 ≠ rdc ESCW (o + k)) : escEqW b e o n j k = 0 := by
  unfold rdc at h4
  rw [escEqW, ite_eq_left h, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
theorem escEqW_hit (j' k' : Word) (hj' : j' = (escNextN b e j).2) (hk' : k' = k + 1) (h : j < e)
    (h1 : (escNextN b e j).1 ≠ 256) (h2 : ¬ (escNextN b e j).2 ≤ j) (h3 : ¬ n ≤ k)
    (h4 : (escNextN b e j).1 = rdc ESCW (o + k)) :
    escEqW b e o n j k = escEqW b e o n j' k' := by
  subst hj' hk'
  unfold rdc at h4
  rw [escEqW, ite_eq_left h, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3,
    ite_eq_right (fun h => h h4)]

grind_pattern [lang_grind] escEqW_end => escEqW b e o n j k
grind_pattern [lang_grind] escEqW_bad => escEqW b e o n j k, escNextN b e j
grind_pattern [lang_grind] escEqW_stuck => escEqW b e o n j k, escNextN b e j
grind_pattern [lang_grind] escEqW_full => escEqW b e o n j k, escNextN b e j
grind_pattern [lang_grind] escEqW_miss => escEqW b e o n j k, escNextN b e j, rdc ESCW (o + k)
grind_pattern [lang_grind] escEqW_hit => escEqW b e o n j k, rdc ESCW (o + k), escEqW b e o n j' k'

end eqW

section digW
variable (b : Array UInt8) (e j k : Word)

theorem escDigW_end (h : ¬ j < e) : escDigW b e j k = k := by
  rw [escDigW, ite_eq_right h]
theorem escDigW_bad (h : j < e) (h1 : (escNextN b e j).1 = 256) : escDigW b e j k = 0 := by
  rw [escDigW, ite_eq_left h, ite_eq_left h1]
theorem escDigW_stuck (h : j < e) (h1 : (escNextN b e j).1 ≠ 256) (h2 : (escNextN b e j).2 ≤ j) :
    escDigW b e j k = 0 := by
  rw [escDigW, ite_eq_left h, ite_eq_right h1, ite_eq_left h2]
theorem escDigW_nodig (h : j < e) (h1 : (escNextN b e j).1 ≠ 256) (h2 : ¬ (escNextN b e j).2 ≤ j)
    (h3 : (escNextN b e j).1 < 48 ∨ 57 < (escNextN b e j).1) : escDigW b e j k = 0 := by
  rw [escDigW, ite_eq_left h, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
theorem escDigW_dig (j' : Word) (hj' : j' = (escNextN b e j).2) (h : j < e)
    (h1 : (escNextN b e j).1 ≠ 256) (h2 : ¬ (escNextN b e j).2 ≤ j)
    (h3 : ¬ ((escNextN b e j).1 < 48 ∨ 57 < (escNextN b e j).1)) :
    escDigW b e j k = escDigW b e j' 1 := by
  subst hj'
  rw [escDigW, ite_eq_left h, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

grind_pattern [lang_grind] escDigW_end => escDigW b e j k
grind_pattern [lang_grind] escDigW_bad => escDigW b e j k, escNextN b e j
grind_pattern [lang_grind] escDigW_stuck => escDigW b e j k, escNextN b e j
grind_pattern [lang_grind] escDigW_nodig => escDigW b e j k, escNextN b e j
grind_pattern [lang_grind] escDigW_dig => escDigW b e j k, escNextN b e j, escDigW b e j' 1

end digW

section hexW
variable (b : Array UInt8) (e j k : Word)

theorem escHexW_end (h : ¬ j < e) : escHexW b e j k = if k = 0 then 1 else 0 := by
  rw [escHexW, ite_eq_right h]
theorem escHexW_bad (h : j < e) (h1 : (escNextN b e j).1 = 256) : escHexW b e j k = 0 := by
  rw [escHexW, ite_eq_left h, ite_eq_left h1]
theorem escHexW_stuck (h : j < e) (h1 : (escNextN b e j).1 ≠ 256) (h2 : (escNextN b e j).2 ≤ j) :
    escHexW b e j k = 0 := by
  rw [escHexW, ite_eq_left h, ite_eq_right h1, ite_eq_left h2]
theorem escHexW_nohex (h : j < e) (h1 : (escNextN b e j).1 ≠ 256) (h2 : ¬ (escNextN b e j).2 ≤ j)
    (h3 : (escNextN b e j).1 < 48 ∨ (57 < (escNextN b e j).1 ∧ (escNextN b e j).1 < 97) ∨
      102 < (escNextN b e j).1) : escHexW b e j k = 0 := by
  rw [escHexW, ite_eq_left h, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
theorem escHexW_hex (j' k' : Word) (hj' : j' = (escNextN b e j).2) (hk' : k' = 1 - k) (h : j < e)
    (h1 : (escNextN b e j).1 ≠ 256) (h2 : ¬ (escNextN b e j).2 ≤ j)
    (h3 : ¬ ((escNextN b e j).1 < 48 ∨ (57 < (escNextN b e j).1 ∧ (escNextN b e j).1 < 97) ∨
      102 < (escNextN b e j).1)) :
    escHexW b e j k = escHexW b e j' k' := by
  subst hj' hk'
  rw [escHexW, ite_eq_left h, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

grind_pattern [lang_grind] escHexW_end => escHexW b e j k
grind_pattern [lang_grind] escHexW_bad => escHexW b e j k, escNextN b e j
grind_pattern [lang_grind] escHexW_stuck => escHexW b e j k, escNextN b e j
grind_pattern [lang_grind] escHexW_nohex => escHexW b e j k, escNextN b e j
grind_pattern [lang_grind] escHexW_hex => escHexW b e j k, escNextN b e j, escHexW b e j' k'

end hexW

section keyW
variable (b : Array UInt8) (i ke t off : Word)

theorem keySlowW_end (h : ¬ t < 71) : keySlowW b i ke t off = 0 := by
  rw [keySlowW, ite_eq_right h]
theorem keySlowW_hit (h : t < 71) (h1 : escEqW b ke off (rdc escKeyLen t) (i + 1) 0 ≠ 0) :
    keySlowW b i ke t off = t + 1 := by
  unfold rdc at h1
  rw [keySlowW, ite_eq_left h, ite_eq_left h1]
theorem keySlowW_miss (t' off' : Word) (ht' : t' = t + 1) (ho' : off' = off + rdc escKeyLen t)
    (h : t < 71) (h1 : escEqW b ke off (rdc escKeyLen t) (i + 1) 0 = 0) :
    keySlowW b i ke t off = keySlowW b i ke t' off' := by
  subst ht' ho'
  unfold rdc at h1 ⊢
  rw [keySlowW, ite_eq_left h, ite_eq_right (fun h => h h1)]

grind_pattern [lang_grind] keySlowW_end => keySlowW b i ke t off
grind_pattern [lang_grind] keySlowW_hit => keySlowW b i ke t off, escEqW b ke off (rdc escKeyLen t) (i + 1) 0
grind_pattern [lang_grind] keySlowW_miss => keySlowW b i ke t off, escEqW b ke off (rdc escKeyLen t) (i + 1) 0,
  keySlowW b i ke t' off'

end keyW

/-! ## Specs -/

section specs
variable (p : Prog) (b : Array UInt8) (hb : b.size < 2 ^ 63)
    (hpb : p.lookup "byte_in" = some byteIn)
    (hph : p.lookup "hex_val" = some hexVal)
    (hp4 : p.lookup "hex4" = some hex4)
    (hpn : p.lookup "esc_next" = some escNext)
    (hpq : p.lookup "esc_eq" = some escEq)
    (hpd : p.lookup "esc_digits" = some escDigits)
    (hpx : p.lookup "esc_hex" = some escHex)
    (hpk : p.lookup "key_slow" = some keySlow)

include hpb hph hp4 hpn in
theorem escNext_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (j e : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "esc_next" [j, e]
    ⦃fun r s' => s' = s₀ ∧ r = [(escNextN b e j).1, (escNextN b e j).2]; ⊤⦄ := by
  rw [invoke_eq _ hpn]
  simp only [callFn, escNext]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    vcgen [exec, step, L.evalE_spec, L.evalC_spec, evalArgs, setLoc, setLocs,
      L.Scan.Str.byteIn_spec p b hpb n, L.Scan.Str.hex4_spec p b hpb hph hp4 n]
    all_goals vc_subst
    all_goals clear hpb hph hp4 hpn
    all_goals subst_vars
    all_goals simp only [Cond.pval, Expr.pval, St.setLoc_loc, L.St.setLoc_mem, St.setLocs_nil,
        St.setLocs_cons, List.headD_cons, List.tail_cons, Locals.init, List.getD_cons_zero,
        List.getD_cons_succ, Cmp.eval, BinOp.eval, Bool.or_eq_true, beq_iff_eq] at *
    all_goals grind (splits := 40) [lang_grind, escNextN]

include hpb hph hp4 hpn in
theorem escEqLoop_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) :
    ⦃fun s => s = s₀⦄
    exec p n escEqLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ s'.loc 3 = s₀.loc 3 ∧ r ≠ .brk ∧
      r.retOr [if s'.loc 4 = s₀.loc 3 then 1 else 0] =
        [escEqW b (s₀.loc 1) (s₀.loc 2) (s₀.loc 3) (s₀.loc 0) (s₀.loc 4)]; ⊤⦄ := by
  induction n generalizing s₀ with
  | zero => vcgen [exec] <;> grind
  | succ n ih =>
    rw [exec, step_while (w := escEqLoop) rfl]
    sym only [lang_grind, Cond.pval, Expr.pval, Cmp.eval] =>
      vcgen [step, evalE, L.evalC_spec, evalArgs, setLoc, setLocs, ih,
        escNext_spec p b hpb hph hp4 hpn n] <;> finish [St.setLoc]

include hpb hph hp4 hpn hpq in
/-- `esc_eq` computes its model. -/
theorem escEqW_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (j e o l : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "esc_eq" [j, e, o, l]
    ⦃fun r s' => s' = s₀ ∧ r = [escEqW b e o l j 0]; ⊤⦄ := by
  rw [invoke_eq _ hpq]
  simp only [callFn, escEq]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind] =>
      vcgen [exec, step, evalE, evalC, evalArgs,
        fun s₀ hm => Triple.step_exec (escEqLoop_spec p b hpb hph hp4 hpn (n + 1) s₀ hm)] <;> finish

include hb hpb hph hp4 hpn hpq in
/-- **`esc_eq(j, e, o, n)`**: whether the body `[j, e)` decodes to the slice `(o, n)` of `ESCW`. -/
@[refines_part ConLeche.Frontend.unescapeGo "comparison with an ASCII literal"]
theorem escEq_spec (h64 : System.Platform.numBits = 64) (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b)
    (j e o l : Word) (hje : j.toNat ≤ e.toNat) (he : e.toNat ≤ b.size) (hol : o.toNat + l.toNat ≤ 438) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "esc_eq" [j, e, o, l]
    ⦃fun r s' => s' = s₀ ∧ r = [UInt64.ofNat (escEqN b j.toNat e.toNat o.toNat l.toNat)]; ⊤⦄ := by
  rw [← escEqW_eq h64 b hb j e o l hje he hol]
  exact escEqW_spec p b hpb hph hp4 hpn hpq n s₀ hm j e o l

include hpb hph hp4 hpn in
theorem escDigitsLoop_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) :
    ⦃fun s => s = s₀⦄
    exec p n escDigitsLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [s'.loc 2] = [escDigW b (s₀.loc 1) (s₀.loc 0) (s₀.loc 2)]; ⊤⦄ := by
  induction n generalizing s₀ with
  | zero => vcgen [exec] <;> grind
  | succ n ih =>
    rw [exec, step_while (w := escDigitsLoop) rfl]
    sym only [lang_grind, Cond.pval, Expr.pval, Cmp.eval] =>
      vcgen [step, evalE, L.evalC_spec, evalArgs, setLoc, setLocs, ih,
        escNext_spec p b hpb hph hp4 hpn n] <;> finish [St.setLoc]

include hpb hph hp4 hpn hpd in
/-- `esc_digits` computes its model. -/
theorem escDigW_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (j e : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "esc_digits" [j, e]
    ⦃fun r s' => s' = s₀ ∧ r = [escDigW b e j 0]; ⊤⦄ := by
  rw [invoke_eq _ hpd]
  simp only [callFn, escDigits]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind] =>
      vcgen [exec, step, evalE, evalC, evalArgs,
        fun s₀ hm => Triple.step_exec (escDigitsLoop_spec p b hpb hph hp4 hpn (n + 1) s₀ hm)] <;> finish

include hb hpb hph hp4 hpn hpd in
/-- **`esc_digits(j, e)`**: whether the body `[j, e)` decodes to a non-empty string of decimal
digits. -/
@[refines_part ConLeche.Frontend.decimalValue? "validity"]
theorem escDigits_spec (h64 : System.Platform.numBits = 64) (n : Nat) (s₀ : St)
    (hm : s₀.mem.arr8 IN = b) (j e : Word) (hje : j.toNat ≤ e.toNat) (he : e.toNat ≤ b.size) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "esc_digits" [j, e]
    ⦃fun r s' => s' = s₀ ∧ r = [UInt64.ofNat (escDigitsN b j.toNat e.toNat)]; ⊤⦄ := by
  rw [← escDigW_eq h64 b hb j e hje he]
  exact escDigW_spec p b hpb hph hp4 hpn hpd n s₀ hm j e

include hpb hph hp4 hpn in
theorem escHexLoop_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) :
    ⦃fun s => s = s₀⦄
    exec p n escHexLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [if s'.loc 2 = 0 then 1 else 0] = [escHexW b (s₀.loc 1) (s₀.loc 0) (s₀.loc 2)]; ⊤⦄ := by
  induction n generalizing s₀ with
  | zero => vcgen [exec] <;> grind
  | succ n ih =>
    rw [exec, step_while (w := escHexLoop) rfl]
    sym only [lang_grind, Cond.pval, Expr.pval, Cmp.eval] =>
      vcgen [step, evalE, L.evalC_spec, evalArgs, setLoc, setLocs, ih,
        escNext_spec p b hpb hph hp4 hpn n] <;> finish [St.setLoc]

include hpb hph hp4 hpn hpx in
/-- `esc_hex` computes its model. -/
theorem escHexW_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (j e : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "esc_hex" [j, e]
    ⦃fun r s' => s' = s₀ ∧ r = [escHexW b e j 0]; ⊤⦄ := by
  rw [invoke_eq _ hpx]
  simp only [callFn, escHex]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind] =>
      vcgen [exec, step, evalE, evalC, evalArgs,
        fun s₀ hm => Triple.step_exec (escHexLoop_spec p b hpb hph hp4 hpn (n + 1) s₀ hm)] <;> finish

include hb hpb hph hp4 hpn hpx in
/-- **`esc_hex(j, e)`**: whether the body `[j, e)` decodes to pairs of lowercase hexadecimal
digits (con-leche's `hexValue?` of the decoded string). -/
@[refines_part ConLeche.Frontend.hexValue? "validity"]
theorem escHex_spec (h64 : System.Platform.numBits = 64) (n : Nat) (s₀ : St)
    (hm : s₀.mem.arr8 IN = b) (j e : Word) (hje : j.toNat ≤ e.toNat) (he : e.toNat ≤ b.size) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "esc_hex" [j, e]
    ⦃fun r s' => s' = s₀ ∧ r = [UInt64.ofNat (escHexN b j.toNat e.toNat)]; ⊤⦄ := by
  rw [← escHexW_eq h64 b hb j e hje he]
  exact escHexW_spec p b hpb hph hp4 hpn hpx n s₀ hm j e

include hpb hph hp4 hpn hpq in
theorem keySlowLoop_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) :
    ⦃fun s => s = s₀⦄
    exec p n keySlowLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [0] = [keySlowW b (s₀.loc 0) (s₀.loc 1) (s₀.loc 2) (s₀.loc 3)]; ⊤⦄ := by
  induction n generalizing s₀ with
  | zero => vcgen [exec] <;> grind
  | succ n ih =>
    rw [exec, step_while (w := keySlowLoop) rfl]
    sym only [lang_grind, Cond.pval, Expr.pval, Cmp.eval] =>
      vcgen [step, L.evalE_spec, L.evalC_spec, evalArgs, setLoc, setLocs, ih,
        escEqW_spec p b hpb hph hp4 hpn hpq n] <;> finish [St.setLoc]

include hpb hph hp4 hpn hpq hpk in
/-- `key_slow` computes its model. -/
theorem keySlowW_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (i ke : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "key_slow" [i, ke]
    ⦃fun r s' => s' = s₀ ∧ r = [keySlowW b i ke 0 0]; ⊤⦄ := by
  rw [invoke_eq _ hpk]
  simp only [callFn, keySlow]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind] =>
      vcgen [exec, step, evalE, evalC, evalArgs,
        fun s₀ hm => Triple.step_exec (keySlowLoop_spec p b hpb hph hp4 hpn hpq (n + 1) s₀ hm)] <;> finish

include hb hpb hph hp4 hpn hpq hpk in
/-- **`key_slow(i, ke)`**: the key code of the key whose quotes are at `i` and `ke`, as
con-leche's `keyOfMember` finds it when the key has an escape (decoded and looked up by
`Key.ofString`). -/
@[refines_part ConLeche.Frontend.keyOfMember "slow path"]
theorem keySlow_spec (h64 : System.Platform.numBits = 64) (n : Nat) (s₀ : St)
    (hm : s₀.mem.arr8 IN = b) (i ke : Word) (hik : i < ke) (he : ke.toNat ≤ b.size) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "key_slow" [i, ke]
    ⦃fun r s' => s' = s₀ ∧ r = [UInt64.ofNat (keySlowN b i.toNat ke.toNat)]; ⊤⦄ := by
  have hik' := UInt64.lt_iff_toNat_lt.mp hik
  have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  rw [← keySlowW_eq h64 b hb i ke (by omega) he (by omega)]
  exact keySlowW_spec p b hpb hph hp4 hpn hpq hpk n s₀ hm i ke

end specs

/-- The program, as `#eval`-able code. -/
def escProg : Prog := [("byte_in", byteIn), ("hex_val", hexVal), ("hex4", hex4),
  ("esc_next", escNext), ("esc_eq", escEq), ("esc_digits", escDigits), ("esc_hex", escHex), ("key_slow", keySlow)]

/-- `f(1, e)` on the quoted string `s` (its body is `[1, e)`), with the L program. -/
def runEsc (f : String) (s : String) (extra : List Word := []) : Option Word :=
  let bs := s.toUTF8.data
  match run escProg 100000 f ([1, UInt64.ofNat (bs.size - 1)] ++ extra) (Mem.ofBytes [(IN, bs)]) with
  | .ok ([r], _) => some r
  | _ => none

/-- `key_slow(0, e)` on the quoted key `s`, and what con-leche makes of it (`keySlowN`). -/
def runKey (s : String) : Option Word × Nat :=
  let bs := s.toUTF8.data
  ((match run escProg 100000 "key_slow" [0, UInt64.ofNat (bs.size - 1)] (Mem.ofBytes [(IN, bs)]) with
    | .ok ([r], _) => some r
    | _ => none), keySlowN bs 0 (bs.size - 1))

-- keys with escapes: `all` (1), `byteArrayVal` (8), `natVal` (41), `value` (71), an unknown key, a non-ASCII one, a
-- surrogate pair, a bad escape
#guard runKey "\"a\\u006cl\"" == (some 1, 1)
#guard runKey "\"byteArra\\u0079Val\"" == (some 8, 8)
#guard runKey "\"\\u006eatVal\"" == (some 41, 41)
#guard runKey "\"valu\\u0065\"" == (some 71, 71)
#guard runKey "\"valu\\u0065s\"" == (some 0, 0)
#guard runKey "\"\\u00e9\"" == (some 0, 0)
#guard runKey "\"\\ud83d\\ude00\"" == (some 0, 0)
#guard runKey "\"a\\ll\"" == (some 0, 0)
-- `implicit` (at `escKeyOff 71 + 7` of `ESCW`) with escapes; a prefix, a longer text
#guard runEsc "esc_eq" "\"impl\\u0069cit\"" [UInt64.ofNat (escKeyOff 71 + 7), 8] == some 1
#guard runEsc "esc_eq" "\"impl\\u0069ci\"" [UInt64.ofNat (escKeyOff 71 + 7), 8] == some 0
#guard runEsc "esc_eq" "\"impl\\u0069citx\"" [UInt64.ofNat (escKeyOff 71 + 7), 8] == some 0
#guard runEsc "esc_eq" "\"\\/\"" [0, 0] == some 0
-- digit strings with escapes; empty, a letter, a non-ASCII character
#guard runEsc "esc_digits" "\"1\\u0032\"" == some 1
#guard runEsc "esc_digits" "\"\"" == some 0
#guard runEsc "esc_digits" "\"\\u0031x\"" == some 0
#guard runEsc "esc_digits" "\"1\\u0660\"" == some 0
-- hex pairs with escapes; empty (no bytes), odd, an uppercase digit, a non-ASCII character
#guard runEsc "esc_hex" "\"0\\u0066a9\"" == some 1
#guard runEsc "esc_hex" "\"\"" == some 1
#guard runEsc "esc_hex" "\"0ff\"" == some 0
#guard runEsc "esc_hex" "\"0F\"" == some 0
#guard runEsc "esc_hex" "\"0\\u0660\"" == some 0
#guard ((["\"0\\u0066a9\"", "\"\"", "\"0ff\"", "\"0F\"", "\"0\\u0660\""].map fun s =>
  let bs := s.toUTF8.data; escHexN bs 1 (bs.size - 1)) == [1, 1, 0, 0, 0])

/-- info: 'L.Scan.Esc.escEq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms escEq_spec
/-- info: 'L.Scan.Esc.escDigits_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms escDigits_spec
/-- info: 'L.Scan.Esc.escHex_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms escHex_spec
/-- info: 'L.Scan.Esc.keySlow_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms keySlow_spec

end L.Scan.Esc
