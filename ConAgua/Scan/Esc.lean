module

meta import ConAgua.L.Semantics
meta import ConAgua.L.Examples
meta import ConAgua.Scan.Str
meta import ConAgua.Scan.EscSpec
public import ConAgua.Scan.EscLink
public import ConAgua.Scan.Str
public import ConAgua.Layout
import ConAgua.Census.Attr
import ConAgua.Front.Preserve
import ConAgua.L.Blocks
import ConAgua.L.GrindAttr
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import Std.WP.Tactic
import Std.WP.Triple.SpecLemmas

@[expose] public section

/-!
# The scanner's slow paths: `esc_eq`, `esc_digits`, `key_slow`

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
* `key_slow(i, ke)`: the key code of the key whose quotes are at `i` and `ke` (`0`: unknown), by
  `esc_eq` against each of con-leche's 65 spellings (`escKeyLen`, in `keyTable`'s order).

The models (`escNextN`, `escEqW`, `escDigW`, `keySlowW`) compute with words, as the L code does;
`ConAgua.Scan.EscLink` proves them equal to con-leche's slow paths.
-/

set_option experimental.vcgen true

open Std.WP
open scoped Lean.Order

namespace L.Scan.Esc

open L.Scan.Str (byteE hex4N hexValN byteIn hexVal hex4)

/-! ## The L code -/

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:606-655 ConLeche.Frontend.unescapeGo -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:575-586 ConLeche.Frontend.escChar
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

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:606-655 ConLeche.Frontend.unescapeGo -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:701-707 ConLeche.Frontend.BinderInfoRec.ofString?
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:775-779 ConLeche.Frontend.HintsRec.ofString?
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

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:606-655 ConLeche.Frontend.unescapeGo -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:679-684 ConLeche.Frontend.decimalValue?
@[no_expose, l_impl ConLeche.Frontend.unescapeGo ConLeche.Frontend.decimalValue?]
def escDigits : FunDecl := lfn (j, e) locals (k, c, d) {
  ⟪escDigitsLoop⟫;
  return k
}

def keySlowLoop : Stmt := lblk (i, ke, t, off, l, m) {
  while t < 65 {
    l := escKeyLen.c8[t];
    m := call esc_eq(i + 1, ke, off, l);
    if m != 0 { return t + 1 };
    off += l;
    t += 1
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:725-735 ConLeche.Frontend.keyOfMember -/
-- con-leche: ConLeche/Frontend/Scan/Records.lean:357-361 ConLeche.Frontend.Key.ofString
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

/-! ## Specs -/

section specs
variable (p : Prog) (b : Array UInt8) (hb : b.size < 2 ^ 63)
    (hpb : p.lookup "byte_in" = some byteIn)
    (hph : p.lookup "hex_val" = some hexVal)
    (hp4 : p.lookup "hex4" = some hex4)
    (hpn : p.lookup "esc_next" = some escNext)
    (hpq : p.lookup "esc_eq" = some escEq)
    (hpd : p.lookup "esc_digits" = some escDigits)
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
        escNext_spec p b hpb hph hp4 hpn n] <;> finish

end specs

end L.Scan.Esc
