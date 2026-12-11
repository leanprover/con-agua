module

import ConAgua.L.VcSubst
meta import ConAgua.L.Semantics
public import ConAgua.Front.FieldsExpr
public import ConAgua.Scan.Line
import ConAgua.Census.Attr
import ConAgua.Front.Preserve
import ConAgua.L.GrindAttr
import Std.Tactic.BVDecide.Normalize.Prop
import Std.WP.Tactic
import Std.WP.Triple.SpecLemmas
import ConAgua.L.For
import ConAgua.Scan.RecordsSpec
import Std.Tactic.BVDecide.Normalize.BitVec

@[expose] public section

/-!
# One pass over a line: the sub-objects

con-ron's `scan_line_fwd` reads a line once and builds its record. Here, in the same shape,
`sub_rec(o, kd, mk)` reads one object of a line's payload at `o`: an expression's sub-object
(`app`, `lam`/`forallE`, `letE`, `const`, `proj`, by the payload key `kd`) or a name
(`str`, `num`). It checks what Stage B's record loop for that object checks (the key set by its
bits `subBit kd`, each key once, the required keys `mk`, the comma alternation), and fills the
slots the record pass reads (`objRecN`, `strRecN`, `numRecN`): `(end, x0, x1, x2, x3)`, `end = 0`
when the object does not scan. Each value is read once (`sub_val`), each number's value once
(`read_nat`).

The model `subN` mirrors the code; `ConAgua.Front.LineRecLink` relates it to Stage B's `objN` and
to the record passes.
-/

set_option experimental.vcgen true

open Std.WP
open scoped Lean.Order

namespace L.Front.LineRec

open L.Scan.Utf8 (byteW)
open L.Scan.Member
open L.Scan.Values
open L.Scan.Records
open L.Front.Fields
open L.Scan.Line (idxCode lineVal)
open L.Scan (IsBad badSurW)

/-! ## The code -/

/-- The key bit of key `k` in the object of payload key `kd`, `0` if the object has no key `k`. -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:2835-2991 ConLeche.Frontend.scanLineLoop
-- con-leche: CHANGED since a13d9937 — `ConLeche.Frontend.scanLineLoop` changed; re-check the L code and its proofs, then delete this line
-- con-leche: CHANGED since a13d9937 — below `ConLeche.Frontend.scanLineLoop`, `ConLeche.Frontend.scanQuotedHex` changed; re-check the L code and its proofs, then delete this line
@[no_expose] def subBitF : FunDecl := lfn (kd, k) {
  if kd == 2 {  -- `app`: `arg`, `fn`
    if k == 3 { return 1 };
    if k == 14 { return 2 };
    return 0
  };
  if kd == 35 || kd == 15 {  -- `lam`, `forallE`: `binderInfo`, `body`, `name`, `type`
    if k == 5 { return 1 };
    if k == 6 { return 2 };
    if k == 40 { return 4 };
    if k == 67 { return 8 };
    return 0
  };
  if kd == 36 {  -- `letE`: `body`, `name`, `nondep`, `type`, `value`
    if k == 6 { return 1 };
    if k == 40 { return 2 };
    if k == 43 { return 4 };
    if k == 67 { return 8 };
    if k == 71 { return 16 };
    return 0
  };
  if kd == 10 {  -- `const`: `name`, `us`
    if k == 40 { return 1 };
    if k == 70 { return 2 };
    return 0
  };
  if kd == 54 {  -- `proj`: `idx`, `struct`, `typeName`
    if k == 21 { return 1 };
    if k == 64 { return 2 };
    if k == 68 { return 4 };
    return 0
  };
  if kd == 62 {  -- a `str` name: `pre`, `str`
    if k == 53 { return 1 };
    if k == 62 { return 2 };
    return 0
  };
  if kd == 44 {  -- a `num` name: `i`, `pre`
    if k == 20 { return 1 };
    if k == 53 { return 2 };
    return 0
  };
  return 0
}

/-- The end of key `k`'s value at `v` (its quote at `ks`), `0` if it does not scan. -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:2835-2991 ConLeche.Frontend.scanLineLoop
-- con-leche: CHANGED since a13d9937 — `ConLeche.Frontend.scanLineLoop` changed; re-check the L code and its proofs, then delete this line
-- con-leche: CHANGED since a13d9937 — below `ConLeche.Frontend.scanLineLoop`, `ConLeche.Frontend.scanQuotedHex` changed; re-check the L code and its proofs, then delete this line
@[no_expose] def subValF : FunDecl := lfn (ks, k, v) locals (e, ok, x) {
  if k == 5 {  -- `binderInfo`
    e := call scan_binder_info(v);
    return e
  };
  if k == 43 {  -- `nondep`
    (ok, x, e) := call scan_bool(v);
    if ok == 0 { return 0 };
    return e
  };
  if k == 70 {  -- `us`
    (e, x) := call scan_nat_list(v);
    return e
  };
  if k == 62 {  -- a name's `str`
    e := call scan_string(v);
    return e
  };
  e := call slot_nat(ks, v);  -- every other key has a number
  return e
}

def subLoop : Stmt := lblk (o, kd, mk, i, w, seen, x0, x1, x2, x3, tag, ks, k, v, e, x, bt) {
  while 0 == 0 {
    (tag, ks, w, k, v) := call next_member(i, w);
    if tag == 0 { return (0, 0, 0, 0, 0) };
    if tag == 1 {
      if w != 0 && seen != 0 { return (0, 0, 0, 0, 0) };
      if (seen & mk) != mk { return (0, 0, 0, 0, 0) };
      return (ks + 1, x0, x1, x2, x3)
    };
    bt := call sub_bit(kd, k);
    if bt == 0 { return (0, 0, 0, 0, 0) };
    if (seen & bt) != 0 { return (0, 0, 0, 0, 0) };
    e := call sub_val(ks, k, v);
    if (k == 62 || k == 5) && 18446744073709551614 <= e { return (e, 0, 0, 0, 0) };
    if e <= ks { return (0, 0, 0, 0, 0) };
    if k == 14 || k == 67 || k == 68 || k == 53 {
      x0 := call read_nat(v, e)
    } else if k == 3 || k == 6 || k == 64 || k == 20 {
      x1 := call read_nat(v, e)
    } else if k == 70 {
      x1 := v
    } else if k == 71 || k == 21 {
      x2 := call read_nat(v, e)
    } else if k == 40 {
      x3 := call read_nat(v, e)
    } else if k == 62 {
      x1 := v + 1;
      x2 := e - 1
    };
    seen := seen | bt;
    i := e;
    w := 0
  }
}

/-- The object of payload key `kd` at `o`, its required keys `mk`: `(end, x0, x1, x2, x3)`. -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:2835-2991 ConLeche.Frontend.scanLineLoop
-- con-leche: CHANGED since a13d9937 — `ConLeche.Frontend.scanLineLoop` changed; re-check the L code and its proofs, then delete this line
-- con-leche: CHANGED since a13d9937 — below `ConLeche.Frontend.scanLineLoop`, `ConLeche.Frontend.scanQuotedHex` changed; re-check the L code and its proofs, then delete this line
@[no_expose] def subRec : FunDecl := lfn (o, kd, mk) locals (i, w, seen, x0, x1, x2, x3, tag, ks, k, v, e, x, bt) {
  if !(o < len(IN.u8) && IN.u8[o] == 123) { return (0, 0, 0, 0, 0) };
  i := o + 1;
  w := 1;
  ⟪subLoop⟫;
  return (0, 0, 0, 0, 0)
}

/-! ### The line -/

/-- An index key `in`/`il`/`ie`: `idx` and the index kind. -/
def lrArmIdx : Stmt := lblk (i, w, ik, pk, pl, idx, a, c, d, tag, ks, k, v, e, x, t0, t1, t2, t3, y) {
  if ik != 0 { return (0, 0, 0, 0, 0, 0) };
  e := call slot_nat(ks, v);
  if e == 0 { return (0, 0, 0, 0, 0, 0) };
  idx := call read_nat(v, e);
  if k == 25 { ik := 1 } else if k == 23 { ik := 2 } else { ik := 3 }
}

/-- `bvar`, `sort` (expressions), `succ`, `param` (levels): one number. -/
def lrArmNat : Stmt := lblk (i, w, ik, pk, pl, idx, a, c, d, tag, ks, k, v, e, x, t0, t1, t2, t3, y) {
  if pk != 0 { return (0, 0, 0, 0, 0, 0) };
  e := call slot_nat(ks, v);
  if e == 0 { return (0, 0, 0, 0, 0, 0) };
  x := call read_nat(v, e);
  if k == 7 { pl := 8; a := x; c := 0; d := 0; pk := 3 }
  else if k == 61 { pl := 9; a := x; c := 0; d := 0; pk := 3 }
  else if k == 65 { pl := 3; a := x; pk := 2 }
  else { pl := 6; a := x; pk := 2 }
}

/-- `max`, `imax`: a list of two numbers. -/
def lrArmList : Stmt := lblk (i, w, ik, pk, pl, idx, a, c, d, tag, ks, k, v, e, x, t0, t1, t2, t3, y) {
  if pk != 0 { return (0, 0, 0, 0, 0, 0) };
  (e, x) := call scan_nat_list(v);
  if e == 0 { return (0, 0, 0, 0, 0, 0) };
  if x != 2 { return (0, 0, 0, 0, 0, 0) };
  if e <= ks { return (0, 0, 0, 0, 0, 0) };
  (y, a, c) := call rec_nat_list(v);
  if k == 38 { pl := 4 } else { pl := 5 };
  pk := 2
}

/-- `str`, `num`: a name. -/
def lrArmName : Stmt := lblk (i, w, ik, pk, pl, idx, a, c, d, tag, ks, k, v, e, x, t0, t1, t2, t3, y) {
  if pk != 0 { return (0, 0, 0, 0, 0, 0) };
  (e, t0, t1, t2, t3) := call sub_rec(v, k, 3);
  if e == 0 { return (0, 0, 0, 0, 0, 0) };
  if k == 62 && 18446744073709551614 <= e { return (e, 0, 0, 0, 0, 0) };
  if e <= ks { return (0, 0, 0, 0, 0, 0) };
  if k == 62 { pl := 1; a := t0; c := t1; d := t2 } else { pl := 2; a := t0; c := t1 };
  pk := 1
}

/-- `app`, `lam`, `forallE`, `letE`, `const`, `proj`: an expression's sub-object. -/
def lrArmExpr : Stmt := lblk (i, w, ik, pk, pl, idx, a, c, d, tag, ks, k, v, e, x, t0, t1, t2, t3, y) {
  if pk != 0 { return (0, 0, 0, 0, 0, 0) };
  if k == 2 || k == 10 { y := 3 } else if k == 36 { y := 27 } else if k == 54 { y := 7 }
  else { y := 15 };
  (e, t0, t1, t2, t3) := call sub_rec(v, k, y);
  if e == 0 { return (0, 0, 0, 0, 0, 0) };
  if (k == 35 || k == 15) && 18446744073709551614 <= e { return (e, 0, 0, 0, 0, 0) };
  if e <= ks { return (0, 0, 0, 0, 0, 0) };
  if k == 2 { pl := 10; a := t0; c := t1; d := t1 }
  else if k == 35 { pl := 11; a := t0; c := t1; d := t1 }
  else if k == 15 { pl := 12; a := t0; c := t1; d := t1 }
  else if k == 36 { pl := 13; a := t0; c := t2; d := t1 }
  else if k == 54 { pl := 14; a := t0; c := t2; d := t1 }
  else { pl := 15; a := t3; c := t1; d := t1 };
  pk := 3
}

/-- `natVal`, `strVal`, `byteArrayVal`: a literal. -/
def lrArmLit : Stmt := lblk (i, w, ik, pk, pl, idx, a, c, d, tag, ks, k, v, e, x, t0, t1, t2, t3, y) {
  if pk != 0 { return (0, 0, 0, 0, 0, 0) };
  if k == 41 { e := call scan_quoted_nat(v) }
  else if k == 8 { e := call spell_slow(v, 3) }
  else { e := call scan_string(v) };
  if e == 0 { return (0, 0, 0, 0, 0, 0) };
  if 18446744073709551614 <= e { return (e, 0, 0, 0, 0, 0) };
  if e <= ks { return (0, 0, 0, 0, 0, 0) };
  if k == 41 {
    -- digits between the quotes (`16`); a digit string written with escapes is `18`, which
    -- `expr_node` does not apply (docs/deviations.md, D60)
    y := call skip_digits(v + 1);
    if y != v + 1 && y < len(IN.u8) && IN.u8[y] == 34 { pl := 16 } else { pl := 18 };
    a := call read_nat(v + 1, e - 1)
  } else if k == 8 { pl := 19; a := 0 } else { pl := 17; a := 0 };
  c := v + 1;
  d := e - 1;
  pk := 3
}

/-- A declaration: validated here, read by `apply_dline`. -/
def lrArmDecl : Stmt := lblk (i, w, ik, pk, pl, idx, a, c, d, tag, ks, k, v, e, x, t0, t1, t2, t3, y) {
  if pk != 0 { return (0, 0, 0, 0, 0, 0) };
  if k == 4 { e := call scan_axiom(v) }
  else if k == 13 { e := call scan_def(v) }
  else if k == 66 { e := call scan_thm(v) }
  else if k == 51 { e := call scan_opaque(v) }
  else if k == 55 { e := call scan_quot(v) }
  else { e := call scan_ind_decl(v) };
  if e == 0 { return (0, 0, 0, 0, 0, 0) };
  if (k == 13 || k == 55) && 18446744073709551614 <= e { return (e, 0, 0, 0, 0, 0) };
  if e <= ks { return (0, 0, 0, 0, 0, 0) };
  pk := 4
}

/-- `meta`: the header. -/
def lrArmMeta : Stmt := lblk (i, w, ik, pk, pl, idx, a, c, d, tag, ks, k, v, e, x, t0, t1, t2, t3, y) {
  if pk != 0 { return (0, 0, 0, 0, 0, 0) };
  if !(v < len(IN.u8) && IN.u8[v] == 123) { return (0, 0, 0, 0, 0, 0) };
  e := call skip_value(v);
  if e == 0 { return (0, 0, 0, 0, 0, 0) };
  if e <= ks { return (0, 0, 0, 0, 0, 0) };
  pl := 7;
  pk := 5
}

/-- One member of the line: its value's end `e`, the kinds, the fields; else `return` zeros. -/
def lrDisp : Stmt := lblk (i, w, ik, pk, pl, idx, a, c, d, tag, ks, k, v, e, x, t0, t1, t2, t3, y) {
  if k == 25 || k == 23 || k == 22 { ⟪lrArmIdx⟫ }
  else if k == 7 || k == 61 || k == 65 || k == 52 { ⟪lrArmNat⟫ }
  else if k == 38 || k == 24 { ⟪lrArmList⟫ }
  else if k == 62 || k == 44 { ⟪lrArmName⟫ }
  else if k == 2 || k == 35 || k == 15 || k == 36 || k == 10 || k == 54 { ⟪lrArmExpr⟫ }
  else if k == 41 || k == 63 || k == 8 { ⟪lrArmLit⟫ }
  else if k == 4 || k == 13 || k == 66 || k == 51 || k == 55 || k == 27 { ⟪lrArmDecl⟫ }
  else if k == 39 { ⟪lrArmMeta⟫ }
  else { return (0, 0, 0, 0, 0, 0) }
}

def lrLoop : Stmt := lblk (i, w, ik, pk, pl, idx, a, c, d, tag, ks, k, v, e, x, t0, t1, t2, t3, y) {
  while 0 == 0 {
    (tag, ks, w, k, v) := call next_member(i, w);
    if tag == 0 { return (0, 0, 0, 0, 0, 0) };
    if tag == 1 {
      if w != 0 && (ik != 0 || pk != 0) { return (0, 0, 0, 0, 0, 0) };
      if pk == 1 && ik == 1 { return (ks + 1, pl, idx, a, c, d) };
      if pk == 2 && ik == 2 { return (ks + 1, pl, idx, a, c, d) };
      if pk == 3 && ik == 3 { return (ks + 1, pl, idx, a, c, d) };
      if pk == 4 && ik == 0 { return (ks + 1, pl, idx, a, c, d) };
      if pk == 5 && ik == 0 { return (ks + 1, pl, idx, a, c, d) };
      return (0, 0, 0, 0, 0, 0)
    };
    ⟪lrDisp⟫;
    i := e;
    w := 0
  }
}

/-- The members of the line after its `{` at `i - 1`: `(end, pl, idx, a, c, d)`, `end` after its
closing brace (`0` if the line does not scan), the fields as the record passes read them (`pl`
`1`–`7` a name, a level or the header, `8`–`19` an expression, `0` a declaration). -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:2835-2991 ConLeche.Frontend.scanLineLoop
-- con-leche: CHANGED since a13d9937 — below `ConLeche.Frontend.scanLineLoop`, `ConLeche.Frontend.scanQuotedHex` changed; re-check the L code and its proofs, then delete this line
-- con-leche: CHANGED since a13d9937 — `ConLeche.Frontend.scanLineLoop` changed; re-check the L code and its proofs, then delete this line
@[no_expose] def lineRec : FunDecl := lfn (i) locals (w, ik, pk, pl, idx, a, c, d, tag, ks, k, v, e, x, t0, t1, t2, t3, y) {
  w := 1;
  ⟪lrLoop⟫;
  return (0, 0, 0, 0, 0, 0)
}

/-! ## The models -/

/-- The key bits (`sub_bit`). -/
def subBit (kd k : Word) : Word :=
  if kd = 2 then appBit k
  else if kd = 35 ∨ kd = 15 then binderBit k
  else if kd = 36 then letEBit k
  else if kd = 10 then constEBit k
  else if kd = 54 then projBit k
  else if kd = 62 then strNameBit k
  else if kd = 44 then numNameBit k
  else 0

/-- A key with a number value. -/
def NumVal (k : Word) : Prop := k ≠ 5 ∧ k ≠ 43 ∧ k ≠ 70 ∧ k ≠ 62

/-- The value ends (`sub_val`). -/
def subVal (b : Array UInt8) (k ks v : Word) : Word :=
  if k = 5 then binderInfoN b v
  else if k = 43 then boolEndN b v
  else if k = 70 then (natListEntryN b v).1
  else if k = 62 then L.Scan.Str.scanStringN b v
  else slotNatN b ks v

/-- The slots after key `k` with its value `[v, e)`. -/
def subPut (b : Array UInt8) (k v e : Word) (o : Obj) : Obj :=
  if k = 14 ∨ k = 67 ∨ k = 68 ∨ k = 53 then ⟨o.e, rdNatN b v e, o.x1, o.x2, o.x3⟩
  else if k = 3 ∨ k = 6 ∨ k = 64 ∨ k = 20 then ⟨o.e, o.x0, rdNatN b v e, o.x2, o.x3⟩
  else if k = 70 then ⟨o.e, o.x0, v, o.x2, o.x3⟩
  else if k = 71 ∨ k = 21 then ⟨o.e, o.x0, o.x1, rdNatN b v e, o.x3⟩
  else if k = 40 then ⟨o.e, o.x0, o.x1, o.x2, rdNatN b v e⟩
  else if k = 62 then ⟨o.e, o.x0, v + 1, e - 1, o.x3⟩
  else o

/-- A failure with the code `c` of a string that is no `String`. -/
def _root_.L.Front.Fields.Obj.bad (c : Word) : Obj := ⟨c, 0, 0, 0, 0⟩

/-- The object loop (`subLoop`): the end and the slots, `Obj.none` when it does not scan, or
`Obj.bad` with a bad string's code (a `str` name's string, a binder's `binderInfo`). -/
def subN (b : Array UInt8) (kd mk i w seen : Word) (o : Obj) : Obj :=
  if (nextMemberN b i w).tag = 0 then .none
  else if (nextMemberN b i w).tag = 1 then
    if (nextMemberN b i w).w ≠ 0 ∧ seen ≠ 0 then .none
    else if seen &&& mk ≠ mk then .none
    else ⟨(nextMemberN b i w).pos + 1, o.x0, o.x1, o.x2, o.x3⟩
  else if subBit kd (nextMemberN b i w).key = 0 then .none
  else if seen &&& subBit kd (nextMemberN b i w).key ≠ 0 then .none
  else if ((nextMemberN b i w).key = 62 ∨ (nextMemberN b i w).key = 5) ∧
      IsBad (subVal b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val) then
    .bad (subVal b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val)
  else if _h : (nextMemberN b i w).pos <
      subVal b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val then
    subN b kd mk (subVal b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val)
      0 (seen ||| subBit kd (nextMemberN b i w).key)
      (subPut b (nextMemberN b i w).key (nextMemberN b i w).val
        (subVal b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val) o)
  else .none
termination_by b.size - i.toNat
decreasing_by
  have hk := nextMemberN_key b i w (nextMemberN_tag b i w (by assumption) (by assumption))
  have := L.Scan.lt_of_lt_ofNat hk.2
  rw [UInt64.le_iff_toNat_le] at hk
  rw [UInt64.lt_iff_toNat_lt] at _h
  omega

/-- `sub_rec(o, kd, mk)`. -/
def subRecN (b : Array UInt8) (o kd mk : Word) : Obj :=
  if o < UInt64.ofNat b.size ∧ byteW b o = 123 then subN b kd mk (o + 1) 1 0 ⟨0, 0, 0, 0, 0⟩
  else .none

section
variable (b : Array UInt8) (kd mk i w seen : Word) (o : Obj)
theorem subN_err (h : (nextMemberN b i w).tag = 0) : subN b kd mk i w seen o = .none := by
  rw [subN, ite_eq_left h]
theorem subN_close (h : (nextMemberN b i w).tag = 1) :
    subN b kd mk i w seen o =
      if (nextMemberN b i w).w ≠ 0 ∧ seen ≠ 0 then .none
      else if seen &&& mk ≠ mk then .none
      else ⟨(nextMemberN b i w).pos + 1, o.x0, o.x1, o.x2, o.x3⟩ := by
  rw [subN, ite_eq_right (by simp [h]), ite_eq_left h]
theorem subN_key (h0 : (nextMemberN b i w).tag ≠ 0) (h1 : (nextMemberN b i w).tag ≠ 1) :
    subN b kd mk i w seen o =
      if subBit kd (nextMemberN b i w).key = 0 then .none
      else if seen &&& subBit kd (nextMemberN b i w).key ≠ 0 then .none
      else if ((nextMemberN b i w).key = 62 ∨ (nextMemberN b i w).key = 5) ∧
          IsBad (subVal b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val) then
        .bad (subVal b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val)
      else if (nextMemberN b i w).pos <
          subVal b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val then
        subN b kd mk
          (subVal b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val)
          0 (seen ||| subBit kd (nextMemberN b i w).key)
          (subPut b (nextMemberN b i w).key (nextMemberN b i w).val
            (subVal b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val) o)
      else .none := by
  rw [subN, ite_eq_right h0, ite_eq_right h1]
  simp only [dite_eq_ite]
end
grind_pattern [lang_grind] subN_err => subN b kd mk i w seen o, nextMemberN b i w
grind_pattern [lang_grind] subN_close => subN b kd mk i w seen o, nextMemberN b i w
grind_pattern [lang_grind] subN_key => subN b kd mk i w seen o, nextMemberN b i w

/-! ### The line's model -/

/-- The line loop's state after a member: the value's end `e` (`0`: the line does not scan), the
index and payload kinds, the fields. -/
structure LRS where
  e : Word
  ik : Word
  pk : Word
  f : Fld

/-- The line does not scan. -/
def LRS.fail : LRS := ⟨0, 0, 0, .none⟩

/-- The line does not scan: a string in it is no `String`, with the code `c`. -/
def LRS.bad (c : Word) : LRS := ⟨c, 0, 0, .none⟩

/-- An index key. -/
def lrIdx (b : Array UInt8) (k ks v ik pk : Word) (f : Fld) : LRS :=
  if ik = 0 ∧ slotNatN b ks v ≠ 0 then
    ⟨slotNatN b ks v, idxCode k, pk, ⟨f.pl, rdNatN b v (slotNatN b ks v), f.a, f.c, f.d⟩⟩
  else .fail

/-- The fields of `bvar`, `sort`, `succ`, `param` with the number `x`. -/
def natF (k : Word) (f : Fld) (x : Word) : Fld :=
  if k = 7 then ⟨8, f.idx, x, 0, 0⟩
  else if k = 61 then ⟨9, f.idx, x, 0, 0⟩
  else if k = 65 then ⟨3, f.idx, x, f.c, f.d⟩
  else ⟨6, f.idx, x, f.c, f.d⟩

/-- `bvar`, `sort`, `succ`, `param`. -/
def lrNat (b : Array UInt8) (k ks v ik pk : Word) (f : Fld) : LRS :=
  if pk = 0 ∧ slotNatN b ks v ≠ 0 then
    ⟨slotNatN b ks v, ik, if k = 7 ∨ k = 61 then 3 else 2,
      natF k f (rdNatN b v (slotNatN b ks v))⟩
  else .fail

/-- `max`, `imax`. -/
def lrList (b : Array UInt8) (k ks v ik pk : Word) (f : Fld) : LRS :=
  if pk = 0 ∧ (natListEntryN b v).1 ≠ 0 ∧ (natListEntryN b v).2 = 2 ∧ ks < (natListEntryN b v).1
  then
    ⟨(natListEntryN b v).1, ik, 2,
      ⟨if k = 38 then 4 else 5, f.idx, (pairEntryN b v).2.1, (pairEntryN b v).2.2, f.d⟩⟩
  else .fail

/-- The fields of a name with the slots `o`. -/
def nameF (k : Word) (f : Fld) (o : Obj) : Fld :=
  if k = 62 then ⟨1, f.idx, o.x0, o.x1, o.x2⟩ else ⟨2, f.idx, o.x0, o.x1, f.d⟩

/-- `str`, `num`. -/
def lrName (b : Array UInt8) (k ks v ik pk : Word) (f : Fld) : LRS :=
  if pk = 0 ∧ (subRecN b v k 3).e ≠ 0 ∧ ks < (subRecN b v k 3).e then
    ⟨(subRecN b v k 3).e, ik, 1, nameF k f (subRecN b v k 3)⟩
  else .fail

/-- The required keys of an expression's sub-object. -/
def exprMask (k : Word) : Word :=
  if k = 2 ∨ k = 10 then 3 else if k = 36 then 27 else if k = 54 then 7 else 15

/-- The fields of an expression with the sub-object's slots `o` (`objFld`'s, without the end). -/
def exprF (k : Word) (f : Fld) (o : Obj) : Fld :=
  ⟨(objFld k o).x0, f.idx, (objFld k o).x1, (objFld k o).x2, (objFld k o).x3⟩

/-- `app`, `lam`, `forallE`, `letE`, `const`, `proj`. -/
def lrExpr (b : Array UInt8) (k ks v ik pk : Word) (f : Fld) : LRS :=
  if pk = 0 ∧ (subRecN b v k (exprMask k)).e ≠ 0 ∧ ks < (subRecN b v k (exprMask k)).e then
    ⟨(subRecN b v k (exprMask k)).e, ik, 3, exprF k f (subRecN b v k (exprMask k))⟩
  else .fail

/-- The end of a literal. -/
def litEnd (b : Array UInt8) (k v : Word) : Word :=
  if k = 41 then quotedNatN b v else if k = 8 then spellSlowN b v 3 else L.Scan.Str.scanStringN b v

/-- `natVal`, `strVal`, `byteArrayVal`. -/
def lrLit (b : Array UInt8) (k ks v ik pk : Word) (f : Fld) : LRS :=
  if pk = 0 ∧ litEnd b k v ≠ 0 ∧ ks < litEnd b k v then
    ⟨litEnd b k v, ik, 3,
      if k = 41 then
        ⟨if natFast b v then 16 else 18,
          f.idx, rdNatN b (v + 1) (litEnd b k v - 1), v + 1, litEnd b k v - 1⟩
      else if k = 8 then ⟨19, f.idx, 0, v + 1, litEnd b k v - 1⟩
      else ⟨17, f.idx, 0, v + 1, litEnd b k v - 1⟩⟩
  else .fail

/-- A declaration (Stage B's value scanner, `lineVal`). -/
def lrDecl (b : Array UInt8) (k ks v ik pk : Word) (f : Fld) : LRS :=
  if pk = 0 ∧ lineVal b k ks v ≠ 0 ∧ ks < lineVal b k ks v then ⟨lineVal b k ks v, ik, 4, f⟩
  else .fail

/-- The header. -/
def lrMeta (b : Array UInt8) (_k ks v ik pk : Word) (f : Fld) : LRS :=
  if pk = 0 ∧ metaN b v ≠ 0 ∧ ks < metaN b v then ⟨metaN b v, ik, 5, ⟨7, f.idx, f.a, f.c, f.d⟩⟩
  else .fail

/-- The value a string key (`lineStr`: a `str` name, `strVal`, `def`, `quot`, `lam`, `forallE`,
`natVal`, `byteArrayVal`) reads: its arm's scanner's end, or its bad string's code. -/
def strEndN (b : Array UInt8) (k v : Word) : Word :=
  if k = 62 then (subRecN b v 62 3).e
  else if k = 35 ∨ k = 15 then (subRecN b v k 15).e
  else if k = 63 then L.Scan.Str.scanStringN b v else lineVal b k 0 v

/-- The key dispatch (`lrDisp`) on a member that is no bad string. -/
def lrStepD (b : Array UInt8) (k ks v ik pk : Word) (f : Fld) : LRS :=
  if k = 25 ∨ k = 23 ∨ k = 22 then lrIdx b k ks v ik pk f
  else if k = 7 ∨ k = 61 ∨ k = 65 ∨ k = 52 then lrNat b k ks v ik pk f
  else if k = 38 ∨ k = 24 then lrList b k ks v ik pk f
  else if k = 62 ∨ k = 44 then lrName b k ks v ik pk f
  else if k = 2 ∨ k = 35 ∨ k = 15 ∨ k = 36 ∨ k = 10 ∨ k = 54 then lrExpr b k ks v ik pk f
  else if k = 41 ∨ k = 63 ∨ k = 8 then lrLit b k ks v ik pk f
  else if k = 4 ∨ k = 13 ∨ k = 66 ∨ k = 51 ∨ k = 55 ∨ k = 27 then lrDecl b k ks v ik pk f
  else if k = 39 then lrMeta b k ks v ik pk f
  else .fail

/-- One member `k` with its quote at `ks` and its value at `v` (`lrDisp`): a string key's
string that is no `String` (no payload before it) fails with its code, else the dispatch. -/
def lrStepN (b : Array UInt8) (k ks v ik pk : Word) (f : Fld) : LRS :=
  if L.Scan.Line.lineStr k ∧ pk = 0 ∧ IsBad (strEndN b k v) then .bad (strEndN b k v)
  else lrStepD b k ks v ik pk f

/-- The line loop (`lrLoop`): its end and fields, `LRS.fail` when the line does not scan,
`LRS.bad` when a string key's string (`lineStr`) is no `String`. -/
def lineRecN (b : Array UInt8) (i w ik pk : Word) (f : Fld) : LRS :=
  if (nextMemberN b i w).tag = 0 then .fail
  else if (nextMemberN b i w).tag = 1 then
    if (nextMemberN b i w).w ≠ 0 ∧ (ik ≠ 0 ∨ pk ≠ 0) then .fail
    else if (pk = 1 ∧ ik = 1) ∨ (pk = 2 ∧ ik = 2) ∨ (pk = 3 ∧ ik = 3) ∨ (pk = 4 ∧ ik = 0) ∨
        (pk = 5 ∧ ik = 0) then ⟨(nextMemberN b i w).pos + 1, ik, pk, f⟩
    else .fail
  else if L.Scan.Line.lineStr (nextMemberN b i w).key ∧
      IsBad (lrStepN b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val ik pk f).e
  then .bad (lrStepN b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val ik pk f).e
  else if _h : (nextMemberN b i w).pos <
      (lrStepN b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val ik pk f).e
  then
    lineRecN b
      (lrStepN b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val ik pk f).e
      0 (lrStepN b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val ik pk f).ik
      (lrStepN b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val ik pk f).pk
      (lrStepN b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val ik pk f).f
  else .fail
termination_by b.size - i.toNat
decreasing_by
  have hk := nextMemberN_key b i w (nextMemberN_tag b i w (by assumption) (by assumption))
  have := L.Scan.lt_of_lt_ofNat hk.2
  rw [UInt64.le_iff_toNat_le] at hk
  rw [UInt64.lt_iff_toNat_lt] at _h
  omega

/-- `line_rec(i)`'s six words. -/
def LRS.enc (r : LRS) : List Word := [r.e, r.f.pl, r.f.idx, r.f.a, r.f.c, r.f.d]

/-- `line_rec(i)`, `i` after the line's `{`. -/
def lineRecEntryN (b : Array UInt8) (i : Word) : LRS := lineRecN b i 1 0 0 .none

section
variable (b : Array UInt8) (i w ik pk : Word) (f : Fld)

/-- A member that scans moves past its key. -/
theorem lrStepD_lt (k ks v : Word) (h : (lrStepD b k ks v ik pk f).e ≠ 0) :
    ks < (lrStepD b k ks v ik pk f).e := by
  unfold lrStepD at h ⊢
  repeat' split at h <;> rename_i hk <;> simp only [hk, reduceIte] at *
  all_goals first
    | (simp only [LRS.fail] at h; exact absurd rfl h)
    | (simp only [lrIdx, lrNat, lrList, lrName, lrExpr, lrLit, lrDecl, lrMeta] at h ⊢
       split at h
       · simp_all [slotNatN_pos]
       · simp [LRS.fail] at h)

/-- A member that scans and is no bad string moves past its key. -/
theorem lrStepN_lt (k ks v : Word) (h : (lrStepN b k ks v ik pk f).e ≠ 0)
    (hb : ¬ (L.Scan.Line.lineStr k ∧ IsBad (lrStepN b k ks v ik pk f).e)) :
    ks < (lrStepN b k ks v ik pk f).e := by
  unfold lrStepN at h hb ⊢
  by_cases hs : L.Scan.Line.lineStr k ∧ pk = 0 ∧ IsBad (strEndN b k v)
  · rw [ite_eq_left hs] at hb; exact absurd ⟨hs.1, hs.2.2⟩ hb
  · rw [ite_eq_right hs] at h ⊢; exact lrStepD_lt b ik pk f k ks v h

theorem lineRecN_err (h : (nextMemberN b i w).tag = 0) : lineRecN b i w ik pk f = .fail := by
  rw [lineRecN, ite_eq_left h]
theorem lineRecN_close (h : (nextMemberN b i w).tag = 1) :
    lineRecN b i w ik pk f =
      if (nextMemberN b i w).w ≠ 0 ∧ (ik ≠ 0 ∨ pk ≠ 0) then .fail
      else if (pk = 1 ∧ ik = 1) ∨ (pk = 2 ∧ ik = 2) ∨ (pk = 3 ∧ ik = 3) ∨ (pk = 4 ∧ ik = 0) ∨
          (pk = 5 ∧ ik = 0) then ⟨(nextMemberN b i w).pos + 1, ik, pk, f⟩
      else .fail := by
  rw [lineRecN, ite_eq_right (by simp [h]), ite_eq_left h]
theorem lineRecN_step (h0 : (nextMemberN b i w).tag ≠ 0) (h1 : (nextMemberN b i w).tag ≠ 1) :
    lineRecN b i w ik pk f =
      if (lrStepN b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val ik pk
          f).e = 0 then .fail
      else if L.Scan.Line.lineStr (nextMemberN b i w).key ∧
          IsBad (lrStepN b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val ik
            pk f).e then
        .bad (lrStepN b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val ik pk f).e
      else lineRecN b
        (lrStepN b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val ik pk f).e
        0 (lrStepN b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val ik pk f).ik
        (lrStepN b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val ik pk f).pk
        ⟨(lrStepN b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val ik pk
            f).f.pl,
          (lrStepN b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val ik pk
            f).f.idx,
          (lrStepN b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val ik pk
            f).f.a,
          (lrStepN b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val ik pk
            f).f.c,
          (lrStepN b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val ik pk
            f).f.d⟩ := by
  rw [lineRecN, ite_eq_right h0, ite_eq_right h1]
  by_cases hb : L.Scan.Line.lineStr (nextMemberN b i w).key ∧
      IsBad (lrStepN b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val ik
        pk f).e
  · have hne : (lrStepN b (nextMemberN b i w).key (nextMemberN b i w).pos (nextMemberN b i w).val ik
        pk f).e ≠ 0 := by intro h; rw [h] at hb; exact L.Scan.isBad_zero hb.2
    rw [ite_eq_left hb, ite_eq_right hne, ite_eq_left hb]
  rw [ite_eq_right hb, ite_eq_right hb]
  split
  · rename_i hlt
    rw [ite_eq_right (fun h => by rw [h] at hlt; exact UInt64.not_lt_zero hlt)]
  · rename_i hlt
    rw [ite_eq_left (Decidable.byContradiction fun hne => hlt (lrStepN_lt b ik pk f _ _ _ hne hb))]
end

grind_pattern [lang_grind] lineRecN_err => lineRecN b i w ik pk f, nextMemberN b i w
grind_pattern [lang_grind] lineRecN_close => lineRecN b i w ik pk f, nextMemberN b i w
grind_pattern [lang_grind] lineRecN_step => lineRecN b i w ik pk f, nextMemberN b i w

/-! ## Specs -/

section specs
variable (p : Prog) (b : Array UInt8) (hb : b.size < 2 ^ 63)
    (hpw : p.lookup "skip_ws" = some L.Scan.Leaves.skipWs)
    (hpd : p.lookup "skip_digits" = some L.Scan.Leaves.skipDigits)
    (hpk : p.lookup "key_end" = some L.Scan.Leaves.keyEnd)
    (hpn : p.lookup "num_end" = some L.Scan.Leaves.numEnd)
    (hpa1 : p.lookup "key_at_g1" = some L.Scan.Key.keyAtG1)
    (hpa2 : p.lookup "key_at_g2" = some L.Scan.Key.keyAtG2)
    (hpa3 : p.lookup "key_at_g3" = some L.Scan.Key.keyAtG3)
    (hpa4 : p.lookup "key_at_g4" = some L.Scan.Key.keyAtG4)
    (hpa5 : p.lookup "key_at_g5" = some L.Scan.Key.keyAtG5)
    (hpa6 : p.lookup "key_at_g6" = some L.Scan.Key.keyAtG6)
    (hpa : p.lookup "key_at" = some L.Scan.Key.keyAt)
    (hpv : p.lookup "value_at" = some L.Scan.Key.valueAt)
    (hpm : p.lookup "next_member" = some nextMember)
    (hps : p.lookup "slot_nat" = some slotNat)
    (hpmw : p.lookup "match_word" = some matchWord)
    (hpi : p.lookup "scan_binder_info" = some scanBinderInfo)
    (hpl : p.lookup "scan_nat_list" = some scanNatList)
    (hpml : p.lookup "match_lit" = some L.Scan.Lit.matchLit)
    (hpbo : p.lookup "scan_bool" = some L.Scan.Lit.scanBool)
    (hpc : p.lookup "utf8_char" = some L.Scan.Utf8.utf8Char)
    (hpu8 : p.lookup "utf8_valid" = some L.Scan.Str.utf8Valid)
    (hpbi : p.lookup "byte_in" = some L.Scan.Str.byteIn)
    (hphv : p.lookup "hex_val" = some L.Scan.Str.hexVal)
    (hp4 : p.lookup "hex4" = some L.Scan.Str.hex4)
    (hpux : p.lookup "u_next" = some L.Scan.Str.uNext)
    (hpue : p.lookup "unescape" = some L.Scan.Str.unescape)
    (hpsc : p.lookup "str_close" = some L.Examples.strClose)
    (hpe : p.lookup "has_escape" = some L.Scan.Leaves.hasEscape)
    (hpt : p.lookup "scan_string" = some L.Scan.Str.scanString)
    (hprn : p.lookup "read_nat" = some readNat)
    (hpsb : p.lookup "sub_bit" = some subBitF)
    (hpsv : p.lookup "sub_val" = some subValF)
    (hpsr : p.lookup "sub_rec" = some subRec)
    (hprp : p.lookup "rec_nat_list" = some recNatList)
    (hpq : p.lookup "scan_quoted_nat" = some scanQuotedNat)
    (hsk : L.Scan.Skip.SkipOK p b)
    (hphn : p.lookup "hints_num" = some hintsNum)
    (hpho : p.lookup "hints_obj" = some hintsObj)
    (hph : p.lookup "scan_hints" = some scanHints)
    (hp_rule : p.lookup "scan_rule" = some scanRule)
    (hp_rules : p.lookup "scan_rules" = some scanRules)
    (hp_indRec : p.lookup "scan_ind_rec" = some scanIndRec)
    (hp_indRecs : p.lookup "scan_ind_recs" = some scanIndRecs)
    (hp_indType : p.lookup "scan_ind_type" = some scanIndType)
    (hp_indTypes : p.lookup "scan_ind_types" = some scanIndTypes)
    (hp_indCtor : p.lookup "scan_ind_ctor" = some scanIndCtor)
    (hp_indCtors : p.lookup "scan_ind_ctors" = some scanIndCtors)
    (hp_axiomD : p.lookup "scan_axiom" = some scanAxiomD)
    (hp_defD : p.lookup "scan_def" = some scanDefD)
    (hp_thmD : p.lookup "scan_thm" = some scanThmD)
    (hp_opaqueD : p.lookup "scan_opaque" = some scanOpaqueD)
    (hp_quotD : p.lookup "scan_quot" = some scanQuotD)
    (hp_indD : p.lookup "scan_ind_decl" = some scanIndD)
    (hplr : p.lookup "line_rec" = some lineRec)
    (hes : L.Scan.Values.EscOK p b)
    (hpkm : p.lookup "key_of_member" = some L.Scan.Values.keyOfMember)
    (hpss : p.lookup "spell_slow" = some L.Scan.Values.spellSlow)
include hb

omit hb in
include hpsb in
attribute [local lang_grind] subBit appBit binderBit letEBit constEBit projBit strNameBit
  numNameBit in
theorem subBit_spec (n : Nat) (s₀ : St) (kd k : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "sub_bit" [kd, k]
    ⦃fun r s' => s' = s₀ ∧ r = [subBit kd k]; ⊤⦄ := by
  rw [invoke_eq _ hpsb]
  simp only [callFn, subBitF]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    vcgen [exec, step, L.evalC_spec, L.evalE_spec, evalArgs, setLoc]
    all_goals vc_subst
    all_goals simp only [Cond.pval, Expr.pval, Locals.init, List.getD_cons_zero,
      List.getD_cons_succ, Cmp.eval, Bool.or_eq_true,
      beq_iff_eq] at *
    all_goals subst_vars
    all_goals grind [subBit, appBit, binderBit, letEBit, constEBit, projBit, strNameBit,
      numNameBit, Sig.retVal, Sig.retOr]

include hpd hpn hps hpmw hpi hpl hpml hpbo hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hpsv hes hpss in
attribute [local lang_grind] subVal boolEndN in
theorem subVal_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (ks k v : Word)
    (hv : v.toNat ≤ b.size) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "sub_val" [ks, k, v]
    ⦃fun r s' => s' = s₀ ∧ r = [subVal b k ks v]; ⊤⦄ := by
  rw [invoke_eq _ hpsv]
  simp only [callFn, subValF]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    have hb64 : b.size < 2 ^ 64 := by omega
    sym only [lang_grind] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs,
        scanBinderInfo_spec p b hb hpmw hpi hes hpss n, L.Scan.Lit.scanBool_spec p hpml hpbo b hb64 n,
        scanNatList_spec p b hb hpd hpn hpl n, slotNat_spec p b hb hpd hpn hps n,
        L.Scan.Str.scanString_spec p b hb hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt n] <;>
        finish

include hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpmw hpi hpl hpml hpbo hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hprn hpsb hpsv hes hpkm hpss in
attribute [local lang_grind] subPut Obj.enc Obj.none Obj.bad IsBad badSurW in
set_option maxHeartbeats 2000000 in
theorem subLoop_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.mem.arr8 IN = b⦄
    exec p n subLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr Obj.none.enc = (subN b (s₀.loc 1) (s₀.loc 2) (s₀.loc 3) (s₀.loc 4) (s₀.loc 5)
        ⟨0, s₀.loc 6, s₀.loc 7, s₀.loc 8, s₀.loc 9⟩).enc; ⊤⦄ := by
  induction n generalizing s₀ with
  | zero => vcgen [exec] <;> grind
  | succ n ih =>
    rw [exec, step_while (w := subLoop) rfl]
    vcgen [step, evalE, evalC, evalArgs, setLoc, setLocs, ih,
      nextMember_spec p b hb hpw hpk hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hpsc hes hpkm n,
      subBit_spec p hpsb n,
      subVal_spec p b hb hpd hpn hps hpmw hpi hpl hpml hpbo hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hpsv hes hpss n,
      readNat_spec p b hprn n] <;> vc_subst <;> grind (gen := 16) only [lang_grind]

include hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpmw hpi hpl hpml hpbo hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hprn hpsb hpsv hpsr hes hpkm hpss in
attribute [local lang_grind] subRecN Obj.enc Obj.none in
theorem subRec_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (o kd mk : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "sub_rec" [o, kd, mk]
    ⦃fun r s' => s' = s₀ ∧ r = (subRecN b o kd mk).enc; ⊤⦄ := by
  rw [invoke_eq _ hpsr]
  simp only [callFn, subRec]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, ld8,
        fun s₀ => Triple.step_exec (subLoop_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpmw hpi hpl hpml hpbo hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hprn hpsb hpsv hes hpkm hpss (n + 1) s₀)] <;>
        finish

/-! ### The line's arms -/

/-- The member the dispatch reads, in the state `s` (`k` at local 11, its quote at 10, its value
at 12, the kinds at 2 and 3, the fields at 4–8). -/
def lrStepS (b : Array UInt8) (s : St) : LRS :=
  lrStepN b (s.loc 11) (s.loc 10) (s.loc 12) (s.loc 2) (s.loc 3)
    ⟨s.loc 4, s.loc 5, s.loc 6, s.loc 7, s.loc 8⟩

/-- What an arm (and the dispatch) does from `s₁`: the memory stays, and it sets `e`, the kinds
and the fields as `lrStepN` says, or returns `lrStepN`'s `e` and zeros, which is `0` or a string
key's bad string's code. -/
def LRArmPost (b : Array UInt8) (s₁ : St) (r : Sig) (s' : St) : Prop :=
  s'.mem = s₁.mem ∧ r ≠ .brk ∧
  (r = .normal →
    s'.loc 13 = (lrStepS b s₁).e ∧ s'.loc 2 = (lrStepS b s₁).ik ∧ s'.loc 3 = (lrStepS b s₁).pk ∧
    s'.loc 4 = (lrStepS b s₁).f.pl ∧ s'.loc 5 = (lrStepS b s₁).f.idx ∧
    s'.loc 6 = (lrStepS b s₁).f.a ∧ s'.loc 7 = (lrStepS b s₁).f.c ∧
    s'.loc 8 = (lrStepS b s₁).f.d ∧ (lrStepS b s₁).e ≠ 0 ∧
    ¬ (L.Scan.Line.lineStr (s₁.loc 11) ∧ IsBad (lrStepS b s₁).e)) ∧
  (r ≠ .normal → r.retOr [] = [(lrStepS b s₁).e, 0, 0, 0, 0, 0] ∧
    ((lrStepS b s₁).e = 0 ∨ (L.Scan.Line.lineStr (s₁.loc 11) ∧ IsBad (lrStepS b s₁).e)))

attribute [local lang_grind] LRS.fail Fld.none in
include hpd hpn hps hprn in
theorem lrArmIdx_spec (n : Nat) (s₁ : St) :
    ⦃fun s => s = s₁ ∧ s.mem.arr8 IN = b ∧ (s.loc 12).toNat ≤ b.size ∧
      (s.loc 11 = 25 ∨ s.loc 11 = 23 ∨ s.loc 11 = 22)⦄
    step p (exec p n) lrArmIdx
    ⦃fun r s' => LRArmPost b s₁ r s'; ⊤⦄ := by
  dsimp only [lrArmIdx]
  vcgen [step, L.evalE_spec, L.evalC_spec, evalArgs, setLoc, setLocs,
      slotNat_spec p b hb hpd hpn hps n, readNat_spec p b hprn n]
  all_goals vc_subst
  all_goals subst_vars
  all_goals try rfl
  all_goals simp only [Cond.pval, Expr.pval, St.setLoc_loc, St.setLocs_nil, St.setLocs_cons,
      List.headD_cons, List.tail_cons, Cmp.eval, beq_iff_eq, bne_iff_ne, ne_eq,
      Nat.reduceEqDiff, reduceIte] at *
  all_goals grind (splits := 40) [lang_grind, LRArmPost, lrStepS, lrStepN, lrStepD, L.Scan.Line.lineStr, lrIdx, idxCode,
    Sig.retOr]

attribute [local lang_grind] LRS.fail Fld.none natF in
include hpd hpn hps hprn in
theorem lrArmNat_spec (n : Nat) (s₁ : St) :
    ⦃fun s => s = s₁ ∧ s.mem.arr8 IN = b ∧ (s.loc 12).toNat ≤ b.size ∧
      (s.loc 11 = 7 ∨ s.loc 11 = 61 ∨ s.loc 11 = 65 ∨ s.loc 11 = 52)⦄
    step p (exec p n) lrArmNat
    ⦃fun r s' => LRArmPost b s₁ r s'; ⊤⦄ := by
  dsimp only [lrArmNat]
  vcgen [step, L.evalE_spec, L.evalC_spec, evalArgs, setLoc, setLocs,
      slotNat_spec p b hb hpd hpn hps n, readNat_spec p b hprn n]
  all_goals vc_subst
  all_goals subst_vars
  all_goals try rfl
  all_goals simp only [Cond.pval, Expr.pval, St.setLoc_loc, St.setLocs_nil, St.setLocs_cons,
      List.headD_cons, List.tail_cons, Cmp.eval,
      beq_iff_eq, bne_iff_ne, ne_eq, Nat.reduceEqDiff, reduceIte] at *
  all_goals grind (splits := 40) [lang_grind, LRArmPost, lrStepS, lrStepN, lrStepD, L.Scan.Line.lineStr, lrNat, natF,
    Sig.retOr]

attribute [local lang_grind] LRS.fail Fld.none in
include hpd hpn hpl hprn hprp in
theorem lrArmList_spec (n : Nat) (s₁ : St) :
    ⦃fun s => s = s₁ ∧ s.mem.arr8 IN = b ∧ (s.loc 12).toNat ≤ b.size ∧
      (s.loc 11 = 38 ∨ s.loc 11 = 24)⦄
    step p (exec p n) lrArmList
    ⦃fun r s' => LRArmPost b s₁ r s'; ⊤⦄ := by
  dsimp only [lrArmList]
  vcgen [step, L.evalE_spec, L.evalC_spec, evalArgs, setLoc, setLocs,
      scanNatList_spec p b hb hpd hpn hpl n, recNatList_spec p b hb hpd hpn hprn hprp n]
  all_goals vc_subst
  all_goals subst_vars
  all_goals try rfl
  all_goals simp only [Cond.pval, Expr.pval, St.setLoc_loc, St.setLocs_nil, St.setLocs_cons,
      List.headD_cons, List.tail_cons, Cmp.eval,
      beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, Nat.reduceEqDiff, reduceIte] at *
  all_goals grind (splits := 40) [lang_grind, LRArmPost, lrStepS, lrStepN, lrStepD, L.Scan.Line.lineStr, lrList, Sig.retOr]

attribute [local lang_grind] LRS.fail Fld.none nameF in
include hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpmw hpi hpl hpml hpbo hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hprn hpsb hpsv hpsr hes hpkm hpss in
theorem lrArmName_spec (n : Nat) (s₁ : St) :
    ⦃fun s => s = s₁ ∧ s.mem.arr8 IN = b ∧ (s.loc 12).toNat ≤ b.size ∧
      (s.loc 11 = 62 ∨ s.loc 11 = 44)⦄
    step p (exec p n) lrArmName
    ⦃fun r s' => LRArmPost b s₁ r s'; ⊤⦄ := by
  dsimp only [lrArmName]
  vcgen [step, L.evalE_spec, L.evalC_spec, evalArgs, setLoc, setLocs,
      subRec_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpmw hpi hpl hpml hpbo hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hprn hpsb hpsv hpsr hes hpkm hpss n]
  all_goals vc_subst
  all_goals subst_vars
  all_goals try rfl
  all_goals simp only [Cond.pval, Expr.pval, St.setLoc_loc, St.setLocs_nil, St.setLocs_cons, Cmp.eval,
      beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, Nat.reduceEqDiff, reduceIte] at *
  all_goals grind (splits := 40) [lang_grind, LRArmPost, lrStepS, lrStepN, lrStepD, strEndN, L.Scan.Line.lineStr, IsBad, badSurW, LRS.bad, lrName, nameF,
    Obj.enc, Sig.retOr]

attribute [local lang_grind] LRS.fail Fld.none in
include hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpmw hpi hpl hpml hpbo hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hprn hpsb hpsv hpsr hes hpkm hpss in
-- The post's string-key conjunct (`lineStr`) and the binders' bad-string branch are decided on
-- every one of the six keys' paths; with the default limit the proof runs out at 200 000 heartbeats.
set_option maxHeartbeats 1000000 in
theorem lrArmExpr_spec (n : Nat) (s₁ : St) :
    ⦃fun s => s = s₁ ∧ s.mem.arr8 IN = b ∧ (s.loc 12).toNat ≤ b.size ∧
      (s.loc 11 = 2 ∨ s.loc 11 = 35 ∨ s.loc 11 = 15 ∨ s.loc 11 = 36 ∨ s.loc 11 = 10 ∨
        s.loc 11 = 54)⦄
    step p (exec p n) lrArmExpr
    ⦃fun r s' => LRArmPost b s₁ r s'; ⊤⦄ := by
  dsimp only [lrArmExpr]
  vcgen [step, L.evalE_spec, L.evalC_spec, evalArgs, setLoc, setLocs,
      subRec_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpmw hpi hpl hpml hpbo hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hprn hpsb hpsv hpsr hes hpkm hpss n]
  all_goals vc_subst
  all_goals subst_vars
  all_goals try rfl
  all_goals simp only [Cond.pval, Expr.pval, St.setLoc_loc, St.setLocs_nil, St.setLocs_cons, Cmp.eval, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, Nat.reduceEqDiff, reduceIte] at *
  all_goals grind (splits := 40) [lang_grind, LRArmPost, lrStepS, lrStepN, lrStepD, strEndN, L.Scan.Line.lineStr,
    IsBad, badSurW, LRS.bad, lrExpr, exprF, exprMask, objFld, Obj.enc, Sig.retOr]

attribute [local lang_grind] LRS.fail Fld.none in
include hpd hpq hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hprn hes hpss in
theorem lrArmLit_spec (n : Nat) (s₁ : St) :
    ⦃fun s => s = s₁ ∧ s.mem.arr8 IN = b ∧ (s.loc 12).toNat ≤ b.size ∧
      (s.loc 11 = 41 ∨ s.loc 11 = 63 ∨ s.loc 11 = 8)⦄
    step p (exec p n) lrArmLit
    ⦃fun r s' => LRArmPost b s₁ r s'; ⊤⦄ := by
  have hq : ∀ v, L.Scan.Values.quotedNatN b v ≠ 0 → (v + 1).toNat ≤ b.size := fun v h => by
    have := L.Scan.Values.quotedNatN_lt b v h
    rw [UInt64.toNat_add]; simp; omega
  dsimp only [lrArmLit]
  vcgen [step, L.evalE_spec, L.evalC_spec, evalArgs, setLoc, setLocs,
      scanQuotedNat_spec p b hb hpd hpq hes hpss n, spellSlow_spec p b hb hes hpss n,
      L.Scan.Leaves.skipDigits_spec p hpd b (by omega) n,
      L.Scan.Str.scanString_spec p b hb hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt n,
      readNat_spec p b hprn n]
  all_goals vc_subst
  all_goals subst_vars
  all_goals try rfl
  all_goals simp only [Cond.pval, Expr.pval, L.Scan.Key.rd8_byteW, L.St.setLoc_mem, St.setLoc_loc, St.setLocs_nil, St.setLocs_cons,
      List.headD_cons, List.tail_cons, Cmp.eval, BinOp.eval,
      beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, Nat.reduceEqDiff, reduceIte] at *
  all_goals grind (splits := 40) [natFast, lang_grind, LRArmPost, lrStepS, lrStepN, lrStepD, strEndN, L.Scan.Line.lineStr, IsBad, badSurW, LRS.bad, lrLit, litEnd,
    lineVal, Sig.retOr]

attribute [local lang_grind] LRS.fail Fld.none in
include hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpmw hpl hpml hpbo hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hphn hpho hph hp_rule hp_rules hp_indRec hp_indRecs hp_indType hp_indTypes hp_indCtor hp_indCtors hp_axiomD hp_defD hp_thmD hp_opaqueD hp_quotD hp_indD hes hpkm hpss in
-- The bad-string branch (`strEndN`, two of the six keys) is decided on every path; with the
-- default limit the proof runs out at 200 000 heartbeats.
set_option maxHeartbeats 1000000 in
theorem lrArmDecl_spec (n : Nat) (s₁ : St) :
    ⦃fun s => s = s₁ ∧ s.mem.arr8 IN = b ∧ (s.loc 12).toNat ≤ b.size ∧
      (s.loc 11 = 4 ∨ s.loc 11 = 13 ∨ s.loc 11 = 66 ∨ s.loc 11 = 51 ∨ s.loc 11 = 55 ∨
        s.loc 11 = 27)⦄
    step p (exec p n) lrArmDecl
    ⦃fun r s' => LRArmPost b s₁ r s'; ⊤⦄ := by
  dsimp only [lrArmDecl]
  vcgen [step, L.evalE_spec, L.evalC_spec, evalArgs, setLoc, setLocs,
      L.Scan.Records.scanAxiomD_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpbo hpsc hp_axiomD hes hpkm n,
      L.Scan.Records.scanDefD_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpmw hphn hpho hph hpl hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hp_defD hes hpkm hpss n,
      L.Scan.Records.scanThmD_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpsc hp_thmD hes hpkm n,
      L.Scan.Records.scanOpaqueD_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpbo hpsc hp_opaqueD hes hpkm n,
      L.Scan.Records.scanQuotD_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hp_quotD hes hpkm n,
      L.Scan.Records.scanIndD_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpbo hpsc hp_rule hp_rules hp_indRec hp_indRecs hp_indType hp_indTypes hp_indCtor hp_indCtors hp_indD hes hpkm n]
  all_goals vc_subst
  all_goals subst_vars
  all_goals try rfl
  all_goals simp only [Cond.pval, Expr.pval, St.setLoc_loc, St.setLocs_nil, St.setLocs_cons,
      List.headD_cons, List.tail_cons, Cmp.eval,
      beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, Nat.reduceEqDiff, reduceIte] at *
  all_goals grind (splits := 40) [lang_grind, LRArmPost, lrStepS, lrStepN, lrStepD, strEndN, L.Scan.Line.lineStr, IsBad, badSurW, LRS.bad, lrDecl, lineVal,
    Sig.retOr]

attribute [local lang_grind] LRS.fail Fld.none in
include hsk in
theorem lrArmMeta_spec (n : Nat) (s₁ : St) :
    ⦃fun s => s = s₁ ∧ s.mem.arr8 IN = b ∧ (s.loc 12).toNat ≤ b.size ∧ s.loc 11 = 39⦄
    step p (exec p n) lrArmMeta
    ⦃fun r s' => LRArmPost b s₁ r s'; ⊤⦄ := by
  have hb64 : b.size < 2 ^ 64 := by omega
  dsimp only [lrArmMeta]
  vcgen [step, L.evalE_spec, L.evalC_spec, evalArgs, setLoc, setLocs,
      hsk n]
  all_goals vc_subst
  all_goals subst_vars
  all_goals try rfl
  all_goals simp only [Cond.pval, Expr.pval, L.rd8, St.setLoc_loc, St.setLocs_nil, St.setLocs_cons,
      List.headD_cons, List.tail_cons, Cmp.eval, Bool.not_eq_true',
      beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq, Nat.reduceEqDiff, reduceIte] at *
  all_goals grind (splits := 40) [lang_grind, LRArmPost, lrStepS, lrStepN, lrStepD, L.Scan.Line.lineStr, lrMeta, metaN, byteW,
    Sig.retOr]

attribute [local lang_grind] LRS.fail Fld.none in
include hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpmw hpi hpl hpml hpbo hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hprn hpsb hpsv hpsr hprp hpq hsk hphn hpho hph hp_rule hp_rules hp_indRec hp_indRecs hp_indType hp_indTypes hp_indCtor hp_indCtors hp_axiomD hp_defD hp_thmD hp_opaqueD hp_quotD hp_indD hes hpkm hpss in
theorem lrDisp_spec (n : Nat) (s₁ : St) :
    ⦃fun s => s = s₁ ∧ s.mem.arr8 IN = b ∧ (s.loc 12).toNat ≤ b.size⦄
    step p (exec p n) lrDisp
    ⦃fun r s' => LRArmPost b s₁ r s'; ⊤⦄ := by
  dsimp only [lrDisp]
  vcgen [step, L.evalE_spec, L.evalC_spec, evalArgs,
      lrArmIdx_spec p b hb hpd hpn hps hprn n,
      lrArmNat_spec p b hb hpd hpn hps hprn n,
      lrArmList_spec p b hb hpd hpn hpl hprn hprp n,
      lrArmName_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpmw hpi hpl hpml hpbo hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hprn hpsb hpsv hpsr hes hpkm hpss n,
      lrArmExpr_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpmw hpi hpl hpml hpbo hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hprn hpsb hpsv hpsr hes hpkm hpss n,
      lrArmLit_spec p b hb hpd hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hprn hpq hes hpss n,
      lrArmDecl_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpmw hpl hpml hpbo hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hphn hpho hph hp_rule hp_rules hp_indRec hp_indRecs hp_indType hp_indTypes hp_indCtor hp_indCtors hp_axiomD hp_defD hp_thmD hp_opaqueD hp_quotD hp_indD hes hpkm hpss n,
      lrArmMeta_spec p b hb hsk n]
  all_goals vc_subst
  all_goals subst_vars
  all_goals try rfl
  all_goals simp only [Cond.pval, Expr.pval, Cmp.eval, Bool.or_eq_true, beq_iff_eq] at *
  all_goals grind (splits := 40) [lang_grind, LRArmPost, lrStepS, lrStepN, lrStepD, strEndN, L.Scan.Line.lineStr, IsBad, badSurW, LRS.bad, Sig.retOr]

attribute [local lang_grind] LRS.fail LRS.enc Fld.none in
include hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpmw hpi hpl hpml hpbo hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hprn hpsb hpsv hpsr hprp hpq hsk hphn hpho hph hp_rule hp_rules hp_indRec hp_indRecs hp_indType hp_indTypes hp_indCtor hp_indCtors hp_axiomD hp_defD hp_thmD hp_opaqueD hp_quotD hp_indD hes hpkm hpss in
theorem lrLoop_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.mem.arr8 IN = b⦄
    exec p n lrLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr LRS.fail.enc = (lineRecN b (s₀.loc 0) (s₀.loc 1) (s₀.loc 2) (s₀.loc 3)
        ⟨s₀.loc 4, s₀.loc 5, s₀.loc 6, s₀.loc 7, s₀.loc 8⟩).enc; ⊤⦄ := by
  induction n generalizing s₀ with
  | zero => vcgen [exec] <;> grind
  | succ n ih =>
    rw [exec, step_while (w := lrLoop) rfl]
    vcgen [step, L.evalE_spec, L.evalC_spec, evalArgs, setLoc, setLocs, ih,
        nextMember_spec p b hb hpw hpk hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hpsc hes hpkm n,
        lrDisp_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpmw hpi hpl hpml hpbo hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hprn hpsb hpsv hpsr hprp hpq hsk hphn hpho hph hp_rule hp_rules hp_indRec hp_indRecs hp_indType hp_indTypes hp_indCtor hp_indCtors hp_axiomD hp_defD hp_thmD hp_opaqueD hp_quotD hp_indD hes hpkm hpss n]
    all_goals vc_subst
    all_goals clear ih hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpmw hpi hpl hpml hpbo hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hprn hpsb hpsv hpsr hprp hpq hsk hphn hpho hph hp_rule hp_rules hp_indRec hp_indRecs hp_indType hp_indTypes hp_indCtor hp_indCtors hp_axiomD hp_defD hp_thmD hp_opaqueD hp_quotD hp_indD
    all_goals subst_vars
    all_goals try rfl
    all_goals simp only [Cond.pval, Expr.pval, St.setLoc_loc, L.St.setLoc_mem, St.setLocs_nil,
        St.setLocs_cons, List.headD_cons, List.tail_cons, Cmp.eval, BinOp.eval, Bool.and_eq_true,
        Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Nat.reduceEqDiff, reduceIte, LRArmPost,
        lrStepS] at *
    all_goals grind (splits := 40) [lang_grind, Sig.retOr, LRS.bad]

attribute [local lang_grind] LRS.fail LRS.enc Fld.none lineRecEntryN in
include hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpmw hpi hpl hpml hpbo hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hprn hpsb hpsv hpsr hprp hpq hsk hphn hpho hph hp_rule hp_rules hp_indRec hp_indRecs hp_indType hp_indTypes hp_indCtor hp_indCtors hp_axiomD hp_defD hp_thmD hp_opaqueD hp_quotD hp_indD hplr hes hpkm hpss in
theorem lineRec_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "line_rec" [i]
    ⦃fun r s' => s' = s₀ ∧ r = (lineRecEntryN b i).enc; ⊤⦄ := by
  rw [invoke_eq _ hplr]
  simp only [callFn, lineRec]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc,
        fun s₀ => Triple.step_exec (lrLoop_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpmw hpi hpl hpml hpbo hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hprn hpsb hpsv hpsr hprp hpq hsk hphn hpho hph hp_rule hp_rules hp_indRec hp_indRecs hp_indType hp_indTypes hp_indCtor hp_indCtors hp_axiomD hp_defD hp_thmD hp_opaqueD hp_quotD hp_indD hes hpkm hpss (n + 1) s₀)] <;> finish

end specs

end L.Front.LineRec
