module

meta import ConAgua.L.Semantics
public import ConAgua.Scan.Member
import ConAgua.Census.Attr
import ConAgua.L.GrindAttr

@[expose] public section

/-!
# The record loops (`scan_fast.rs:1434-3724`), validating only

One L function per record kind, as in Rust: `scan_X(i)` is Rust's `scan_X` (the opening brace)
with its `scan_X_loop` spliced in. The loop calls `next_member` and dispatches on the key code:
each key of the record checks its `seen` bit, scans its value, and sets the bit; any other key
is an error (`UnknownKey`). Each is proved against the generic model `objN` of
`ConAgua.Scan.Member` with the record's `bit`, `val`, `mask` (the specs are in `ConAgua.Scan.RecordsSpec`).
-/

set_option experimental.vcgen true

open Std.WP
open scoped Lean.Order

namespace L.Scan.Records

open L.Scan.Member
open L.Scan.Values

grind_pattern [lang_grind] slotNatN_pos => slotNatN b ks v

/-- The end of a `true`/`false` at `v`, or `0`: what `scan_bool`'s three results
(`L.Scan.Lit.encBool`) say, read as the L code reads them. -/
def boolEndN (b : Array UInt8) (v : Word) : Word :=
  if (L.Scan.Lit.encBool (L.Scan.Lit.scanBoolN b v.toNat) v).headD 0 = 0 then 0
  else (L.Scan.Lit.encBool (L.Scan.Lit.scanBoolN b v.toNat) v).tail.tail.headD 0

attribute [local lang_grind] boolEndN

/-! ## `scan_str_name`: `{"pre":p,"str":s}` -/

def strNameLoop : Stmt := lblk (i, w, seen, tag, ks, k, v, e, ok, x) {
  while 0 == 0 {
    (tag, ks, w, k, v) := call next_member(i, w);
    if tag == 0 { return 0 };
    if tag == 1 {
      if w != 0 && seen != 0 { return 0 };
      if (seen & 3) != 3 { return 0 };
      return ks + 1
    };
    if k == 52 {  -- `pre`
      if (seen & 1) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 1
    } else if k == 61 {  -- `str`
      if (seen & 2) != 0 { return 0 };
      e := call scan_string(v);
      if e == 0 { return 0 };
      if 18446744073709551614 <= e { return e };
      if e <= ks { return 0 };
      seen := seen | 2
    } else {
      return 0
    };
    i := e;
    w := 0
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1184-1188 ConLeche.Frontend.scanStrName -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1134-1182 ConLeche.Frontend.scanStrNameLoop
@[no_expose, l_impl ConLeche.Frontend.scanStrName ConLeche.Frontend.scanStrNameLoop]
def scanStrName : FunDecl := lfn (i) locals (w, seen, tag, ks, k, v, e, ok, x) {
  if i < len(IN.u8) && IN.u8[i] == 123 {
    i += 1;
    w := 1;
    ⟪strNameLoop⟫
  };
  return 0
}

/-- The key bits of `{"pre":p,"str":s}`. -/
def strNameBit (k : Word) : Word :=
  if k = 52 then 1 else if k = 61 then 2 else 0
/-- The value scanners of `{"pre":p,"str":s}`. -/
def strNameVal (b : Array UInt8) (k ks v : Word) : Word :=
  if k = 52 then slotNatN b ks v else if k = 61 then L.Scan.Str.scanStringN b v else 0
/-- `scan_str_name(i)`. -/
def strNameN (b : Array UInt8) (i : Word) : Word := objEntryN strNameBit (strNameVal b) 3 2 b i

/-! ## `scan_num_name`: `{"i":n,"pre":p}` -/

def numNameLoop : Stmt := lblk (i, w, seen, tag, ks, k, v, e, ok, x) {
  while 0 == 0 {
    (tag, ks, w, k, v) := call next_member(i, w);
    if tag == 0 { return 0 };
    if tag == 1 {
      if w != 0 && seen != 0 { return 0 };
      if (seen & 3) != 3 { return 0 };
      return ks + 1
    };
    if k == 19 {  -- `i`
      if (seen & 1) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 1
    } else if k == 52 {  -- `pre`
      if (seen & 2) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 2
    } else {
      return 0
    };
    i := e;
    w := 0
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1239-1243 ConLeche.Frontend.scanNumName -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1190-1237 ConLeche.Frontend.scanNumNameLoop
@[no_expose, l_impl ConLeche.Frontend.scanNumName ConLeche.Frontend.scanNumNameLoop]
def scanNumName : FunDecl := lfn (i) locals (w, seen, tag, ks, k, v, e, ok, x) {
  if i < len(IN.u8) && IN.u8[i] == 123 {
    i += 1;
    w := 1;
    ⟪numNameLoop⟫
  };
  return 0
}

/-- The key bits of `{"i":n,"pre":p}`. -/
def numNameBit (k : Word) : Word :=
  if k = 19 then 1 else if k = 52 then 2 else 0
/-- The value scanners of `{"i":n,"pre":p}`. -/
def numNameVal (b : Array UInt8) (k ks v : Word) : Word :=
  if k = 19 then slotNatN b ks v else if k = 52 then slotNatN b ks v else 0
/-- `scan_num_name(i)`. -/
def numNameN (b : Array UInt8) (i : Word) : Word := objEntryN numNameBit (numNameVal b) 3 0 b i

/-! ## `scan_app`: `{"arg":A,"fn":F}` -/

def appLoop : Stmt := lblk (i, w, seen, tag, ks, k, v, e, ok, x) {
  while 0 == 0 {
    (tag, ks, w, k, v) := call next_member(i, w);
    if tag == 0 { return 0 };
    if tag == 1 {
      if w != 0 && seen != 0 { return 0 };
      if (seen & 3) != 3 { return 0 };
      return ks + 1
    };
    if k == 3 {  -- `arg`
      if (seen & 1) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 1
    } else if k == 13 {  -- `fn`
      if (seen & 2) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 2
    } else {
      return 0
    };
    i := e;
    w := 0
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1294-1298 ConLeche.Frontend.scanAppExpr -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1245-1292 ConLeche.Frontend.scanAppExprLoop
@[no_expose, l_impl ConLeche.Frontend.scanAppExpr ConLeche.Frontend.scanAppExprLoop]
def scanApp : FunDecl := lfn (i) locals (w, seen, tag, ks, k, v, e, ok, x) {
  if i < len(IN.u8) && IN.u8[i] == 123 {
    i += 1;
    w := 1;
    ⟪appLoop⟫
  };
  return 0
}

/-- The key bits of `{"arg":A,"fn":F}`. -/
def appBit (k : Word) : Word :=
  if k = 3 then 1 else if k = 13 then 2 else 0
/-- The value scanners of `{"arg":A,"fn":F}`. -/
def appVal (b : Array UInt8) (k ks v : Word) : Word :=
  if k = 3 then slotNatN b ks v else if k = 13 then slotNatN b ks v else 0
/-- `scan_app(i)`. -/
def appN (b : Array UInt8) (i : Word) : Word := objEntryN appBit (appVal b) 3 0 b i

/-! ## `scan_binder`: a `lam` or `forallE` binder (con-leche's two loops have the same keys; Rust's `scan_binder_expr_loop`) -/

def binderLoop : Stmt := lblk (i, w, seen, tag, ks, k, v, e, ok, x) {
  while 0 == 0 {
    (tag, ks, w, k, v) := call next_member(i, w);
    if tag == 0 { return 0 };
    if tag == 1 {
      if w != 0 && seen != 0 { return 0 };
      if (seen & 15) != 15 { return 0 };
      return ks + 1
    };
    if k == 5 {  -- `binderInfo`
      if (seen & 1) != 0 { return 0 };
      e := call scan_binder_info(v);
      if e == 0 { return 0 };
      if 18446744073709551614 <= e { return e };
      if e <= ks { return 0 };
      seen := seen | 1
    } else if k == 6 {  -- `body`
      if (seen & 2) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 2
    } else if k == 39 {  -- `name`
      if (seen & 4) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 4
    } else if k == 66 {  -- `type`
      if (seen & 8) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 8
    } else {
      return 0
    };
    i := e;
    w := 0
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1368-1372 ConLeche.Frontend.scanLamExpr
con-leche: ConLeche/Frontend/Scan/Scanner.lean:1442-1446 ConLeche.Frontend.scanForallExpr -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1300-1366 ConLeche.Frontend.scanLamExprLoop
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1374-1440 ConLeche.Frontend.scanForallExprLoop
@[no_expose, l_impl ConLeche.Frontend.scanLamExpr ConLeche.Frontend.scanForallExpr ConLeche.Frontend.scanLamExprLoop ConLeche.Frontend.scanForallExprLoop]
def scanBinder : FunDecl := lfn (i) locals (w, seen, tag, ks, k, v, e, ok, x) {
  if i < len(IN.u8) && IN.u8[i] == 123 {
    i += 1;
    w := 1;
    ⟪binderLoop⟫
  };
  return 0
}

/-- The key bits of a `lam` or `forallE` binder (con-leche's two loops have the same keys; Rust's `scan_binder_expr_loop`). -/
def binderBit (k : Word) : Word :=
  if k = 5 then 1 else if k = 6 then 2 else if k = 39 then 4 else if k = 66 then 8 else 0
/-- The value scanners of a `lam` or `forallE` binder (con-leche's two loops have the same keys; Rust's `scan_binder_expr_loop`). -/
def binderVal (b : Array UInt8) (k ks v : Word) : Word :=
  if k = 5 then binderInfoN b v else if k = 6 then slotNatN b ks v else if k = 39 then slotNatN b ks v else if k = 66 then slotNatN b ks v else 0
/-- `scan_binder(i)`. -/
def binderN (b : Array UInt8) (i : Word) : Word := objEntryN binderBit (binderVal b) 15 1 b i

/-! ## `scan_let`: a `letE` -/

def letELoop : Stmt := lblk (i, w, seen, tag, ks, k, v, e, ok, x) {
  while 0 == 0 {
    (tag, ks, w, k, v) := call next_member(i, w);
    if tag == 0 { return 0 };
    if tag == 1 {
      if w != 0 && seen != 0 { return 0 };
      if (seen & 27) != 27 { return 0 };
      return ks + 1
    };
    if k == 6 {  -- `body`
      if (seen & 1) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 1
    } else if k == 39 {  -- `name`
      if (seen & 2) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 2
    } else if k == 42 {  -- `nondep`
      if (seen & 4) != 0 { return 0 };
      (ok, x, e) := call scan_bool(v);
      if ok == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 4
    } else if k == 66 {  -- `type`
      if (seen & 8) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 8
    } else if k == 70 {  -- `value`
      if (seen & 16) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 16
    } else {
      return 0
    };
    i := e;
    w := 0
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1525-1529 ConLeche.Frontend.scanLetExpr -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1448-1523 ConLeche.Frontend.scanLetExprLoop
@[no_expose, l_impl ConLeche.Frontend.scanLetExpr ConLeche.Frontend.scanLetExprLoop]
def scanLetE : FunDecl := lfn (i) locals (w, seen, tag, ks, k, v, e, ok, x) {
  if i < len(IN.u8) && IN.u8[i] == 123 {
    i += 1;
    w := 1;
    ⟪letELoop⟫
  };
  return 0
}

/-- The key bits of a `letE`. -/
def letEBit (k : Word) : Word :=
  if k = 6 then 1 else if k = 39 then 2 else if k = 42 then 4 else if k = 66 then 8 else if k = 70 then 16 else 0
/-- The value scanners of a `letE`. -/
def letEVal (b : Array UInt8) (k ks v : Word) : Word :=
  if k = 6 then slotNatN b ks v else if k = 39 then slotNatN b ks v else if k = 42 then boolEndN b v else if k = 66 then slotNatN b ks v else if k = 70 then slotNatN b ks v else 0
/-- `scan_let(i)`. -/
def letEN (b : Array UInt8) (i : Word) : Word := objEntryN letEBit (letEVal b) 27 0 b i

/-! ## `scan_const`: `{"name":N,"us":[…]}` -/

def constELoop : Stmt := lblk (i, w, seen, tag, ks, k, v, e, ok, x) {
  while 0 == 0 {
    (tag, ks, w, k, v) := call next_member(i, w);
    if tag == 0 { return 0 };
    if tag == 1 {
      if w != 0 && seen != 0 { return 0 };
      if (seen & 3) != 3 { return 0 };
      return ks + 1
    };
    if k == 39 {  -- `name`
      if (seen & 1) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 1
    } else if k == 69 {  -- `us`
      if (seen & 2) != 0 { return 0 };
      (e, x) := call scan_nat_list(v);
      if e == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 2
    } else {
      return 0
    };
    i := e;
    w := 0
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1581-1585 ConLeche.Frontend.scanConstExpr -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1531-1579 ConLeche.Frontend.scanConstExprLoop
@[no_expose, l_impl ConLeche.Frontend.scanConstExpr ConLeche.Frontend.scanConstExprLoop]
def scanConstE : FunDecl := lfn (i) locals (w, seen, tag, ks, k, v, e, ok, x) {
  if i < len(IN.u8) && IN.u8[i] == 123 {
    i += 1;
    w := 1;
    ⟪constELoop⟫
  };
  return 0
}

/-- The key bits of `{"name":N,"us":[…]}`. -/
def constEBit (k : Word) : Word :=
  if k = 39 then 1 else if k = 69 then 2 else 0
/-- The value scanners of `{"name":N,"us":[…]}`. -/
def constEVal (b : Array UInt8) (k ks v : Word) : Word :=
  if k = 39 then slotNatN b ks v else if k = 69 then (natListEntryN b v).1 else 0
/-- `scan_const(i)`. -/
def constEN (b : Array UInt8) (i : Word) : Word := objEntryN constEBit (constEVal b) 3 0 b i

/-! ## `scan_proj`: `{"idx":i,"struct":S,"typeName":T}` -/

def projLoop : Stmt := lblk (i, w, seen, tag, ks, k, v, e, ok, x) {
  while 0 == 0 {
    (tag, ks, w, k, v) := call next_member(i, w);
    if tag == 0 { return 0 };
    if tag == 1 {
      if w != 0 && seen != 0 { return 0 };
      if (seen & 7) != 7 { return 0 };
      return ks + 1
    };
    if k == 20 {  -- `idx`
      if (seen & 1) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 1
    } else if k == 63 {  -- `struct`
      if (seen & 2) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 2
    } else if k == 67 {  -- `typeName`
      if (seen & 4) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 4
    } else {
      return 0
    };
    i := e;
    w := 0
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1645-1649 ConLeche.Frontend.scanProjExpr -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1587-1643 ConLeche.Frontend.scanProjExprLoop
@[no_expose, l_impl ConLeche.Frontend.scanProjExpr ConLeche.Frontend.scanProjExprLoop]
def scanProj : FunDecl := lfn (i) locals (w, seen, tag, ks, k, v, e, ok, x) {
  if i < len(IN.u8) && IN.u8[i] == 123 {
    i += 1;
    w := 1;
    ⟪projLoop⟫
  };
  return 0
}

/-- The key bits of `{"idx":i,"struct":S,"typeName":T}`. -/
def projBit (k : Word) : Word :=
  if k = 20 then 1 else if k = 63 then 2 else if k = 67 then 4 else 0
/-- The value scanners of `{"idx":i,"struct":S,"typeName":T}`. -/
def projVal (b : Array UInt8) (k ks v : Word) : Word :=
  if k = 20 then slotNatN b ks v else if k = 63 then slotNatN b ks v else if k = 67 then slotNatN b ks v else 0
/-- `scan_proj(i)`. -/
def projN (b : Array UInt8) (i : Word) : Word := objEntryN projBit (projVal b) 7 0 b i

/-! ## `scan_rule`: a recursor rule -/

def ruleLoop : Stmt := lblk (i, w, seen, tag, ks, k, v, e, ok, x) {
  while 0 == 0 {
    (tag, ks, w, k, v) := call next_member(i, w);
    if tag == 0 { return 0 };
    if tag == 1 {
      if w != 0 && seen != 0 { return 0 };
      if (seen & 7) != 7 { return 0 };
      return ks + 1
    };
    if k == 10 {  -- `ctor`
      if (seen & 1) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 1
    } else if k == 41 {  -- `nfields`
      if (seen & 2) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 2
    } else if k == 57 {  -- `rhs`
      if (seen & 4) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 4
    } else {
      return 0
    };
    i := e;
    w := 0
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1709-1713 ConLeche.Frontend.scanRule -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1651-1707 ConLeche.Frontend.scanRuleLoop
@[no_expose, l_impl ConLeche.Frontend.scanRule ConLeche.Frontend.scanRuleLoop]
def scanRule : FunDecl := lfn (i) locals (w, seen, tag, ks, k, v, e, ok, x) {
  if i < len(IN.u8) && IN.u8[i] == 123 {
    i += 1;
    w := 1;
    ⟪ruleLoop⟫
  };
  return 0
}

/-- The key bits of a recursor rule. -/
def ruleBit (k : Word) : Word :=
  if k = 10 then 1 else if k = 41 then 2 else if k = 57 then 4 else 0
/-- The value scanners of a recursor rule. -/
def ruleVal (b : Array UInt8) (k ks v : Word) : Word :=
  if k = 10 then slotNatN b ks v else if k = 41 then slotNatN b ks v else if k = 57 then slotNatN b ks v else 0
/-- `scan_rule(i)`. -/
def ruleN (b : Array UInt8) (i : Word) : Word := objEntryN ruleBit (ruleVal b) 7 0 b i

/-! ## `scan_rules`: the `[…]` of rules -/

def rulesLoop : Stmt := lblk (i, cnt, w, c, e) {
  while i < len(IN.u8) {
    c := IN.u8[i];
    if c == 32 || c == 9 || c == 13 {
      i += 1
    } else if c == 93 {
      if w != 0 && cnt != 0 { return 0 };
      return i + 1
    } else if c == 44 {
      if w != 0 { return 0 };
      i += 1;
      w := 1
    } else if c == 123 {
      if w == 0 { return 0 };
      e := call scan_rule(i);
      if e == 0 { return 0 };
      if e <= i { return 0 };
      cnt += 1;
      i := e;
      w := 0
    } else {
      return 0
    }
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1743-1747 ConLeche.Frontend.scanRules -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1715-1741 ConLeche.Frontend.scanRuleListLoop
@[no_expose, l_impl ConLeche.Frontend.scanRules ConLeche.Frontend.scanRuleListLoop]
def scanRules : FunDecl := lfn (i) locals (cnt, w, c, e) {
  if i < len(IN.u8) && IN.u8[i] == 91 {
    i += 1;
    w := 1;
    ⟪rulesLoop⟫
  };
  return 0
}

/-- `scan_rules(i)`. -/
def rulesN (b : Array UInt8) (i : Word) : Word := objListEntryN (ruleN b) b i

/-! ## `scan_ind_rec`: a recursor of an inductive declaration -/

def indRecLoop : Stmt := lblk (i, w, seen, tag, ks, k, v, e, ok, x) {
  while 0 == 0 {
    (tag, ks, w, k, v) := call next_member(i, w);
    if tag == 0 { return 0 };
    if tag == 1 {
      if w != 0 && seen != 0 { return 0 };
      if (seen & 2047) != 2047 { return 0 };
      return ks + 1
    };
    if k == 1 {  -- `all`
      if (seen & 1) != 0 { return 0 };
      (e, x) := call scan_nat_list(v);
      if e == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 1
    } else if k == 31 {  -- `isUnsafe`
      if (seen & 2) != 0 { return 0 };
      (ok, x, e) := call scan_bool(v);
      if ok == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 2
    } else if k == 32 {  -- `k`
      if (seen & 4) != 0 { return 0 };
      (ok, x, e) := call scan_bool(v);
      if ok == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 4
    } else if k == 36 {  -- `levelParams`
      if (seen & 8) != 0 { return 0 };
      (e, x) := call scan_nat_list(v);
      if e == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 8
    } else if k == 39 {  -- `name`
      if (seen & 16) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 16
    } else if k == 45 {  -- `numIndices`
      if (seen & 32) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 32
    } else if k == 46 {  -- `numMinors`
      if (seen & 64) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 64
    } else if k == 47 {  -- `numMotives`
      if (seen & 128) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 128
    } else if k == 49 {  -- `numParams`
      if (seen & 256) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 256
    } else if k == 58 {  -- `rules`
      if (seen & 512) != 0 { return 0 };
      e := call scan_rules(v);
      if e == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 512
    } else if k == 66 {  -- `type`
      if (seen & 1024) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 1024
    } else {
      return 0
    };
    i := e;
    w := 0
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1884-1888 ConLeche.Frontend.scanIndRec -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1749-1882 ConLeche.Frontend.scanIndRecLoop
@[no_expose, l_impl ConLeche.Frontend.scanIndRec ConLeche.Frontend.scanIndRecLoop]
def scanIndRec : FunDecl := lfn (i) locals (w, seen, tag, ks, k, v, e, ok, x) {
  if i < len(IN.u8) && IN.u8[i] == 123 {
    i += 1;
    w := 1;
    ⟪indRecLoop⟫
  };
  return 0
}

/-- The key bits of a recursor of an inductive declaration. -/
def indRecBit (k : Word) : Word :=
  if k = 1 then 1 else if k = 31 then 2 else if k = 32 then 4 else if k = 36 then 8 else if k = 39 then 16 else if k = 45 then 32 else if k = 46 then 64 else if k = 47 then 128 else if k = 49 then 256 else if k = 58 then 512 else if k = 66 then 1024 else 0
/-- The value scanners of a recursor of an inductive declaration. -/
def indRecVal (b : Array UInt8) (k ks v : Word) : Word :=
  if k = 1 then (natListEntryN b v).1 else if k = 31 then boolEndN b v else if k = 32 then boolEndN b v else if k = 36 then (natListEntryN b v).1 else if k = 39 then slotNatN b ks v else if k = 45 then slotNatN b ks v else if k = 46 then slotNatN b ks v else if k = 47 then slotNatN b ks v else if k = 49 then slotNatN b ks v else if k = 58 then rulesN b v else if k = 66 then slotNatN b ks v else 0
/-- `scan_ind_rec(i)`. -/
def indRecN (b : Array UInt8) (i : Word) : Word := objEntryN indRecBit (indRecVal b) 2047 0 b i

/-! ## `scan_ind_recs`: the `[…]` of recursors -/

def indRecsLoop : Stmt := lblk (i, cnt, w, c, e) {
  while i < len(IN.u8) {
    c := IN.u8[i];
    if c == 32 || c == 9 || c == 13 {
      i += 1
    } else if c == 93 {
      if w != 0 && cnt != 0 { return 0 };
      return i + 1
    } else if c == 44 {
      if w != 0 { return 0 };
      i += 1;
      w := 1
    } else if c == 123 {
      if w == 0 { return 0 };
      e := call scan_ind_rec(i);
      if e == 0 { return 0 };
      if e <= i { return 0 };
      cnt += 1;
      i := e;
      w := 0
    } else {
      return 0
    }
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1918-1922 ConLeche.Frontend.scanIndRecs -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1890-1916 ConLeche.Frontend.scanIndRecListLoop
@[no_expose, l_impl ConLeche.Frontend.scanIndRecs ConLeche.Frontend.scanIndRecListLoop]
def scanIndRecs : FunDecl := lfn (i) locals (cnt, w, c, e) {
  if i < len(IN.u8) && IN.u8[i] == 91 {
    i += 1;
    w := 1;
    ⟪indRecsLoop⟫
  };
  return 0
}

/-- `scan_ind_recs(i)`. -/
def indRecsN (b : Array UInt8) (i : Word) : Word := objListEntryN (indRecN b) b i

/-! ## `scan_ind_type`: a type of an inductive declaration -/

def indTypeLoop : Stmt := lblk (i, w, seen, tag, ks, k, v, e, ok, x) {
  while 0 == 0 {
    (tag, ks, w, k, v) := call next_member(i, w);
    if tag == 0 { return 0 };
    if tag == 1 {
      if w != 0 && seen != 0 { return 0 };
      if (seen & 2039) != 2039 { return 0 };
      return ks + 1
    };
    if k == 1 {  -- `all`
      if (seen & 1) != 0 { return 0 };
      (e, x) := call scan_nat_list(v);
      if e == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 1
    } else if k == 11 {  -- `ctors`
      if (seen & 2) != 0 { return 0 };
      (e, x) := call scan_nat_list(v);
      if e == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 2
    } else if k == 15 {  -- `hasEta`
      if (seen & 16384) != 0 { return 0 };
      (ok, x, e) := call scan_bool(v);
      if ok == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 16384
    } else if k == 16 {  -- `hasLargeElim`
      if (seen & 32768) != 0 { return 0 };
      (ok, x, e) := call scan_bool(v);
      if ok == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 32768
    } else if k == 17 {  -- `hasProjections`
      if (seen & 8192) != 0 { return 0 };
      (ok, x, e) := call scan_bool(v);
      if ok == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 8192
    } else if k == 27 {  -- `isImpredicative`
      if (seen & 2048) != 0 { return 0 };
      (ok, x, e) := call scan_bool(v);
      if ok == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 2048
    } else if k == 28 {  -- `isK`
      if (seen & 4096) != 0 { return 0 };
      (ok, x, e) := call scan_bool(v);
      if ok == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 4096
    } else if k == 29 {  -- `isRec`
      if (seen & 4) != 0 { return 0 };
      (ok, x, e) := call scan_bool(v);
      if ok == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 4
    } else if k == 30 {  -- `isReflexive`
      if (seen & 8) != 0 { return 0 };
      (ok, x, e) := call scan_bool(v);
      if ok == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 8
    } else if k == 31 {  -- `isUnsafe`
      if (seen & 16) != 0 { return 0 };
      (ok, x, e) := call scan_bool(v);
      if ok == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 16
    } else if k == 36 {  -- `levelParams`
      if (seen & 32) != 0 { return 0 };
      (e, x) := call scan_nat_list(v);
      if e == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 32
    } else if k == 39 {  -- `name`
      if (seen & 64) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 64
    } else if k == 45 {  -- `numIndices`
      if (seen & 128) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 128
    } else if k == 48 {  -- `numNested`
      if (seen & 256) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 256
    } else if k == 49 {  -- `numParams`
      if (seen & 512) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 512
    } else if k == 66 {  -- `type`
      if (seen & 1024) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 1024
    } else {
      return 0
    };
    i := e;
    w := 0
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:2105-2110 ConLeche.Frontend.scanIndType -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1924-2103 ConLeche.Frontend.scanIndTypeLoop
@[no_expose, l_impl ConLeche.Frontend.scanIndType ConLeche.Frontend.scanIndTypeLoop]
def scanIndType : FunDecl := lfn (i) locals (w, seen, tag, ks, k, v, e, ok, x) {
  if i < len(IN.u8) && IN.u8[i] == 123 {
    i += 1;
    w := 1;
    ⟪indTypeLoop⟫
  };
  return 0
}

/-- The key bits of a type of an inductive declaration. -/
def indTypeBit (k : Word) : Word :=
  if k = 1 then 1 else if k = 11 then 2 else if k = 15 then 16384 else if k = 16 then 32768 else if k = 17 then 8192 else if k = 27 then 2048 else if k = 28 then 4096 else if k = 29 then 4 else if k = 30 then 8 else if k = 31 then 16 else if k = 36 then 32 else if k = 39 then 64 else if k = 45 then 128 else if k = 48 then 256 else if k = 49 then 512 else if k = 66 then 1024 else 0
/-- The value scanners of a type of an inductive declaration. -/
def indTypeVal (b : Array UInt8) (k ks v : Word) : Word :=
  if k = 1 then (natListEntryN b v).1 else if k = 11 then (natListEntryN b v).1 else if k = 15 then boolEndN b v else if k = 16 then boolEndN b v else if k = 17 then boolEndN b v else if k = 27 then boolEndN b v else if k = 28 then boolEndN b v else if k = 29 then boolEndN b v else if k = 30 then boolEndN b v else if k = 31 then boolEndN b v else if k = 36 then (natListEntryN b v).1 else if k = 39 then slotNatN b ks v else if k = 45 then slotNatN b ks v else if k = 48 then slotNatN b ks v else if k = 49 then slotNatN b ks v else if k = 66 then slotNatN b ks v else 0
/-- `scan_ind_type(i)`. -/
def indTypeN (b : Array UInt8) (i : Word) : Word := objEntryN indTypeBit (indTypeVal b) 2039 0 b i

/-! ## `scan_ind_types`: the `[…]` of types -/

def indTypesLoop : Stmt := lblk (i, cnt, w, c, e) {
  while i < len(IN.u8) {
    c := IN.u8[i];
    if c == 32 || c == 9 || c == 13 {
      i += 1
    } else if c == 93 {
      if w != 0 && cnt != 0 { return 0 };
      return i + 1
    } else if c == 44 {
      if w != 0 { return 0 };
      i += 1;
      w := 1
    } else if c == 123 {
      if w == 0 { return 0 };
      e := call scan_ind_type(i);
      if e == 0 { return 0 };
      if e <= i { return 0 };
      cnt += 1;
      i := e;
      w := 0
    } else {
      return 0
    }
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:2140-2144 ConLeche.Frontend.scanIndTypes -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:2112-2138 ConLeche.Frontend.scanIndTypeListLoop
@[no_expose, l_impl ConLeche.Frontend.scanIndTypes ConLeche.Frontend.scanIndTypeListLoop]
def scanIndTypes : FunDecl := lfn (i) locals (cnt, w, c, e) {
  if i < len(IN.u8) && IN.u8[i] == 91 {
    i += 1;
    w := 1;
    ⟪indTypesLoop⟫
  };
  return 0
}

/-- `scan_ind_types(i)`. -/
def indTypesN (b : Array UInt8) (i : Word) : Word := objListEntryN (indTypeN b) b i

/-! ## `scan_ind_ctor`: a constructor of an inductive declaration -/

def indCtorLoop : Stmt := lblk (i, w, seen, tag, ks, k, v, e, ok, x) {
  while 0 == 0 {
    (tag, ks, w, k, v) := call next_member(i, w);
    if tag == 0 { return 0 };
    if tag == 1 {
      if w != 0 && seen != 0 { return 0 };
      if (seen & 252) != 252 { return 0 };
      return ks + 1
    };
    if k == 8 {  -- `cidx`
      if (seen & 1) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 1
    } else if k == 25 {  -- `induct`
      if (seen & 2) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 2
    } else if k == 31 {  -- `isUnsafe`
      if (seen & 4) != 0 { return 0 };
      (ok, x, e) := call scan_bool(v);
      if ok == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 4
    } else if k == 36 {  -- `levelParams`
      if (seen & 8) != 0 { return 0 };
      (e, x) := call scan_nat_list(v);
      if e == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 8
    } else if k == 39 {  -- `name`
      if (seen & 16) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 16
    } else if k == 44 {  -- `numFields`
      if (seen & 32) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 32
    } else if k == 49 {  -- `numParams`
      if (seen & 64) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 64
    } else if k == 66 {  -- `type`
      if (seen & 128) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 128
    } else {
      return 0
    };
    i := e;
    w := 0
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:2253-2259 ConLeche.Frontend.scanIndCtor -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:2146-2251 ConLeche.Frontend.scanIndCtorLoop
@[no_expose, l_impl ConLeche.Frontend.scanIndCtor ConLeche.Frontend.scanIndCtorLoop]
def scanIndCtor : FunDecl := lfn (i) locals (w, seen, tag, ks, k, v, e, ok, x) {
  if i < len(IN.u8) && IN.u8[i] == 123 {
    i += 1;
    w := 1;
    ⟪indCtorLoop⟫
  };
  return 0
}

/-- The key bits of a constructor of an inductive declaration. -/
def indCtorBit (k : Word) : Word :=
  if k = 8 then 1 else if k = 25 then 2 else if k = 31 then 4 else if k = 36 then 8 else if k = 39 then 16 else if k = 44 then 32 else if k = 49 then 64 else if k = 66 then 128 else 0
/-- The value scanners of a constructor of an inductive declaration. -/
def indCtorVal (b : Array UInt8) (k ks v : Word) : Word :=
  if k = 8 then slotNatN b ks v else if k = 25 then slotNatN b ks v else if k = 31 then boolEndN b v else if k = 36 then (natListEntryN b v).1 else if k = 39 then slotNatN b ks v else if k = 44 then slotNatN b ks v else if k = 49 then slotNatN b ks v else if k = 66 then slotNatN b ks v else 0
/-- `scan_ind_ctor(i)`. -/
def indCtorN (b : Array UInt8) (i : Word) : Word := objEntryN indCtorBit (indCtorVal b) 252 0 b i

/-! ## `scan_ind_ctors`: the `[…]` of constructors -/

def indCtorsLoop : Stmt := lblk (i, cnt, w, c, e) {
  while i < len(IN.u8) {
    c := IN.u8[i];
    if c == 32 || c == 9 || c == 13 {
      i += 1
    } else if c == 93 {
      if w != 0 && cnt != 0 { return 0 };
      return i + 1
    } else if c == 44 {
      if w != 0 { return 0 };
      i += 1;
      w := 1
    } else if c == 123 {
      if w == 0 { return 0 };
      e := call scan_ind_ctor(i);
      if e == 0 { return 0 };
      if e <= i { return 0 };
      cnt += 1;
      i := e;
      w := 0
    } else {
      return 0
    }
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:2289-2293 ConLeche.Frontend.scanIndCtors -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:2261-2287 ConLeche.Frontend.scanIndCtorListLoop
@[no_expose, l_impl ConLeche.Frontend.scanIndCtors ConLeche.Frontend.scanIndCtorListLoop]
def scanIndCtors : FunDecl := lfn (i) locals (cnt, w, c, e) {
  if i < len(IN.u8) && IN.u8[i] == 91 {
    i += 1;
    w := 1;
    ⟪indCtorsLoop⟫
  };
  return 0
}

/-- `scan_ind_ctors(i)`. -/
def indCtorsN (b : Array UInt8) (i : Word) : Word := objListEntryN (indCtorN b) b i

/-! ## `scan_axiom`: an `axiom` declaration -/

def axiomDLoop : Stmt := lblk (i, w, seen, tag, ks, k, v, e, ok, x) {
  while 0 == 0 {
    (tag, ks, w, k, v) := call next_member(i, w);
    if tag == 0 { return 0 };
    if tag == 1 {
      if w != 0 && seen != 0 { return 0 };
      if (seen & 15) != 15 { return 0 };
      return ks + 1
    };
    if k == 31 {  -- `isUnsafe`
      if (seen & 1) != 0 { return 0 };
      (ok, x, e) := call scan_bool(v);
      if ok == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 1
    } else if k == 36 {  -- `levelParams`
      if (seen & 2) != 0 { return 0 };
      (e, x) := call scan_nat_list(v);
      if e == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 2
    } else if k == 39 {  -- `name`
      if (seen & 4) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 4
    } else if k == 66 {  -- `type`
      if (seen & 8) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 8
    } else {
      return 0
    };
    i := e;
    w := 0
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:2364-2368 ConLeche.Frontend.scanAxiomDecl -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:2295-2362 ConLeche.Frontend.scanAxiomDeclLoop
@[no_expose, l_impl ConLeche.Frontend.scanAxiomDecl ConLeche.Frontend.scanAxiomDeclLoop]
def scanAxiomD : FunDecl := lfn (i) locals (w, seen, tag, ks, k, v, e, ok, x) {
  if i < len(IN.u8) && IN.u8[i] == 123 {
    i += 1;
    w := 1;
    ⟪axiomDLoop⟫
  };
  return 0
}

/-- The key bits of an `axiom` declaration. -/
def axiomDBit (k : Word) : Word :=
  if k = 31 then 1 else if k = 36 then 2 else if k = 39 then 4 else if k = 66 then 8 else 0
/-- The value scanners of an `axiom` declaration. -/
def axiomDVal (b : Array UInt8) (k ks v : Word) : Word :=
  if k = 31 then boolEndN b v else if k = 36 then (natListEntryN b v).1 else if k = 39 then slotNatN b ks v else if k = 66 then slotNatN b ks v else 0
/-- `scan_axiom(i)`. -/
def axiomDN (b : Array UInt8) (i : Word) : Word := objEntryN axiomDBit (axiomDVal b) 15 0 b i

/-! ## `scan_def`: a `def` declaration -/

def defDLoop : Stmt := lblk (i, w, seen, tag, ks, k, v, e, ok, x) {
  while 0 == 0 {
    (tag, ks, w, k, v) := call next_member(i, w);
    if tag == 0 { return 0 };
    if tag == 1 {
      if w != 0 && seen != 0 { return 0 };
      if (seen & 124) != 124 { return 0 };
      return ks + 1
    };
    if k == 1 {  -- `all`
      if (seen & 1) != 0 { return 0 };
      (e, x) := call scan_nat_list(v);
      if e == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 1
    } else if k == 18 {  -- `hints`
      if (seen & 2) != 0 { return 0 };
      e := call scan_hints(v);
      if e == 0 { return 0 };
      if 18446744073709551614 <= e { return e };
      if e <= ks { return 0 };
      seen := seen | 2
    } else if k == 36 {  -- `levelParams`
      if (seen & 4) != 0 { return 0 };
      (e, x) := call scan_nat_list(v);
      if e == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 4
    } else if k == 39 {  -- `name`
      if (seen & 8) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 8
    } else if k == 59 {  -- `safety`
      if (seen & 16) != 0 { return 0 };
      e := call scan_string(v);
      if e == 0 { return 0 };
      if 18446744073709551614 <= e { return e };
      if e <= ks { return 0 };
      seen := seen | 16
    } else if k == 66 {  -- `type`
      if (seen & 32) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 32
    } else if k == 70 {  -- `value`
      if (seen & 64) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 64
    } else {
      return 0
    };
    i := e;
    w := 0
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:2467-2473 ConLeche.Frontend.scanDefDecl -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:2370-2465 ConLeche.Frontend.scanDefDeclLoop
@[no_expose, l_impl ConLeche.Frontend.scanDefDecl ConLeche.Frontend.scanDefDeclLoop]
def scanDefD : FunDecl := lfn (i) locals (w, seen, tag, ks, k, v, e, ok, x) {
  if i < len(IN.u8) && IN.u8[i] == 123 {
    i += 1;
    w := 1;
    ⟪defDLoop⟫
  };
  return 0
}

/-- The key bits of a `def` declaration. -/
def defDBit (k : Word) : Word :=
  if k = 1 then 1 else if k = 18 then 2 else if k = 36 then 4 else if k = 39 then 8 else if k = 59 then 16 else if k = 66 then 32 else if k = 70 then 64 else 0
/-- The value scanners of a `def` declaration. -/
def defDVal (b : Array UInt8) (k ks v : Word) : Word :=
  if k = 1 then (natListEntryN b v).1 else if k = 18 then hintsN b v else if k = 36 then (natListEntryN b v).1 else if k = 39 then slotNatN b ks v else if k = 59 then L.Scan.Str.scanStringN b v else if k = 66 then slotNatN b ks v else if k = 70 then slotNatN b ks v else 0
/-- `scan_def(i)`. -/
def defDN (b : Array UInt8) (i : Word) : Word := objEntryN defDBit (defDVal b) 124 18 b i

/-! ## `scan_thm`: a `thm` declaration -/

def thmDLoop : Stmt := lblk (i, w, seen, tag, ks, k, v, e, ok, x) {
  while 0 == 0 {
    (tag, ks, w, k, v) := call next_member(i, w);
    if tag == 0 { return 0 };
    if tag == 1 {
      if w != 0 && seen != 0 { return 0 };
      if (seen & 30) != 30 { return 0 };
      return ks + 1
    };
    if k == 1 {  -- `all`
      if (seen & 1) != 0 { return 0 };
      (e, x) := call scan_nat_list(v);
      if e == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 1
    } else if k == 36 {  -- `levelParams`
      if (seen & 2) != 0 { return 0 };
      (e, x) := call scan_nat_list(v);
      if e == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 2
    } else if k == 39 {  -- `name`
      if (seen & 4) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 4
    } else if k == 66 {  -- `type`
      if (seen & 8) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 8
    } else if k == 70 {  -- `value`
      if (seen & 16) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 16
    } else {
      return 0
    };
    i := e;
    w := 0
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:2552-2556 ConLeche.Frontend.scanThmDecl -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:2475-2550 ConLeche.Frontend.scanThmDeclLoop
@[no_expose, l_impl ConLeche.Frontend.scanThmDecl ConLeche.Frontend.scanThmDeclLoop]
def scanThmD : FunDecl := lfn (i) locals (w, seen, tag, ks, k, v, e, ok, x) {
  if i < len(IN.u8) && IN.u8[i] == 123 {
    i += 1;
    w := 1;
    ⟪thmDLoop⟫
  };
  return 0
}

/-- The key bits of a `thm` declaration. -/
def thmDBit (k : Word) : Word :=
  if k = 1 then 1 else if k = 36 then 2 else if k = 39 then 4 else if k = 66 then 8 else if k = 70 then 16 else 0
/-- The value scanners of a `thm` declaration. -/
def thmDVal (b : Array UInt8) (k ks v : Word) : Word :=
  if k = 1 then (natListEntryN b v).1 else if k = 36 then (natListEntryN b v).1 else if k = 39 then slotNatN b ks v else if k = 66 then slotNatN b ks v else if k = 70 then slotNatN b ks v else 0
/-- `scan_thm(i)`. -/
def thmDN (b : Array UInt8) (i : Word) : Word := objEntryN thmDBit (thmDVal b) 30 0 b i

/-! ## `scan_opaque`: an `opaque` declaration -/

def opaqueDLoop : Stmt := lblk (i, w, seen, tag, ks, k, v, e, ok, x) {
  while 0 == 0 {
    (tag, ks, w, k, v) := call next_member(i, w);
    if tag == 0 { return 0 };
    if tag == 1 {
      if w != 0 && seen != 0 { return 0 };
      if (seen & 62) != 62 { return 0 };
      return ks + 1
    };
    if k == 1 {  -- `all`
      if (seen & 1) != 0 { return 0 };
      (e, x) := call scan_nat_list(v);
      if e == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 1
    } else if k == 31 {  -- `isUnsafe`
      if (seen & 2) != 0 { return 0 };
      (ok, x, e) := call scan_bool(v);
      if ok == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 2
    } else if k == 36 {  -- `levelParams`
      if (seen & 4) != 0 { return 0 };
      (e, x) := call scan_nat_list(v);
      if e == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 4
    } else if k == 39 {  -- `name`
      if (seen & 8) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 8
    } else if k == 66 {  -- `type`
      if (seen & 16) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 16
    } else if k == 70 {  -- `value`
      if (seen & 32) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 32
    } else {
      return 0
    };
    i := e;
    w := 0
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:2645-2649 ConLeche.Frontend.scanOpaqueDecl -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:2558-2643 ConLeche.Frontend.scanOpaqueDeclLoop
@[no_expose, l_impl ConLeche.Frontend.scanOpaqueDecl ConLeche.Frontend.scanOpaqueDeclLoop]
def scanOpaqueD : FunDecl := lfn (i) locals (w, seen, tag, ks, k, v, e, ok, x) {
  if i < len(IN.u8) && IN.u8[i] == 123 {
    i += 1;
    w := 1;
    ⟪opaqueDLoop⟫
  };
  return 0
}

/-- The key bits of an `opaque` declaration. -/
def opaqueDBit (k : Word) : Word :=
  if k = 1 then 1 else if k = 31 then 2 else if k = 36 then 4 else if k = 39 then 8 else if k = 66 then 16 else if k = 70 then 32 else 0
/-- The value scanners of an `opaque` declaration. -/
def opaqueDVal (b : Array UInt8) (k ks v : Word) : Word :=
  if k = 1 then (natListEntryN b v).1 else if k = 31 then boolEndN b v else if k = 36 then (natListEntryN b v).1 else if k = 39 then slotNatN b ks v else if k = 66 then slotNatN b ks v else if k = 70 then slotNatN b ks v else 0
/-- `scan_opaque(i)`. -/
def opaqueDN (b : Array UInt8) (i : Word) : Word := objEntryN opaqueDBit (opaqueDVal b) 62 0 b i

/-! ## `scan_quot`: a `quot` declaration -/

def quotDLoop : Stmt := lblk (i, w, seen, tag, ks, k, v, e, ok, x) {
  while 0 == 0 {
    (tag, ks, w, k, v) := call next_member(i, w);
    if tag == 0 { return 0 };
    if tag == 1 {
      if w != 0 && seen != 0 { return 0 };
      if (seen & 15) != 15 { return 0 };
      return ks + 1
    };
    if k == 33 {  -- `kind`
      if (seen & 1) != 0 { return 0 };
      e := call scan_string(v);
      if e == 0 { return 0 };
      if 18446744073709551614 <= e { return e };
      if e <= ks { return 0 };
      seen := seen | 1
    } else if k == 36 {  -- `levelParams`
      if (seen & 2) != 0 { return 0 };
      (e, x) := call scan_nat_list(v);
      if e == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 2
    } else if k == 39 {  -- `name`
      if (seen & 4) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 4
    } else if k == 66 {  -- `type`
      if (seen & 8) != 0 { return 0 };
      e := call slot_nat(ks, v);
      if e == 0 { return 0 };
      seen := seen | 8
    } else {
      return 0
    };
    i := e;
    w := 0
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:2720-2724 ConLeche.Frontend.scanQuotDecl -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:2651-2718 ConLeche.Frontend.scanQuotDeclLoop
@[no_expose, l_impl ConLeche.Frontend.scanQuotDecl ConLeche.Frontend.scanQuotDeclLoop]
def scanQuotD : FunDecl := lfn (i) locals (w, seen, tag, ks, k, v, e, ok, x) {
  if i < len(IN.u8) && IN.u8[i] == 123 {
    i += 1;
    w := 1;
    ⟪quotDLoop⟫
  };
  return 0
}

/-- The key bits of a `quot` declaration. -/
def quotDBit (k : Word) : Word :=
  if k = 33 then 1 else if k = 36 then 2 else if k = 39 then 4 else if k = 66 then 8 else 0
/-- The value scanners of a `quot` declaration. -/
def quotDVal (b : Array UInt8) (k ks v : Word) : Word :=
  if k = 33 then L.Scan.Str.scanStringN b v else if k = 36 then (natListEntryN b v).1 else if k = 39 then slotNatN b ks v else if k = 66 then slotNatN b ks v else 0
/-- `scan_quot(i)`. -/
def quotDN (b : Array UInt8) (i : Word) : Word := objEntryN quotDBit (quotDVal b) 15 1 b i

/-! ## `scan_ind_decl`: an `inductive` declaration -/

def indDLoop : Stmt := lblk (i, w, seen, tag, ks, k, v, e, ok, x) {
  while 0 == 0 {
    (tag, ks, w, k, v) := call next_member(i, w);
    if tag == 0 { return 0 };
    if tag == 1 {
      if w != 0 && seen != 0 { return 0 };
      if (seen & 26) != 26 { return 0 };
      return ks + 1
    };
    if k == 1 {  -- `all`
      if (seen & 1) != 0 { return 0 };
      (e, x) := call scan_nat_list(v);
      if e == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 1
    } else if k == 11 {  -- `ctors`
      if (seen & 2) != 0 { return 0 };
      e := call scan_ind_ctors(v);
      if e == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 2
    } else if k == 31 {  -- `isUnsafe`
      if (seen & 4) != 0 { return 0 };
      (ok, x, e) := call scan_bool(v);
      if ok == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 4
    } else if k == 55 {  -- `recs`
      if (seen & 8) != 0 { return 0 };
      e := call scan_ind_recs(v);
      if e == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 8
    } else if k == 68 {  -- `types`
      if (seen & 16) != 0 { return 0 };
      e := call scan_ind_types(v);
      if e == 0 { return 0 };
      if e <= ks { return 0 };
      seen := seen | 16
    } else {
      return 0
    };
    i := e;
    w := 0
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:2805-2809 ConLeche.Frontend.scanIndDecl -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:2726-2803 ConLeche.Frontend.scanIndDeclLoop
@[no_expose, l_impl ConLeche.Frontend.scanIndDecl ConLeche.Frontend.scanIndDeclLoop]
def scanIndD : FunDecl := lfn (i) locals (w, seen, tag, ks, k, v, e, ok, x) {
  if i < len(IN.u8) && IN.u8[i] == 123 {
    i += 1;
    w := 1;
    ⟪indDLoop⟫
  };
  return 0
}

/-- The key bits of an `inductive` declaration. -/
def indDBit (k : Word) : Word :=
  if k = 1 then 1 else if k = 11 then 2 else if k = 31 then 4 else if k = 55 then 8 else if k = 68 then 16 else 0
/-- The value scanners of an `inductive` declaration. -/
def indDVal (b : Array UInt8) (k _ks v : Word) : Word :=
  if k = 1 then (natListEntryN b v).1 else if k = 11 then indCtorsN b v else if k = 31 then boolEndN b v else if k = 55 then indRecsN b v else if k = 68 then indTypesN b v else 0
/-- `scan_ind_decl(i)`. -/
def indDN (b : Array UInt8) (i : Word) : Word := objEntryN indDBit (indDVal b) 26 0 b i

end L.Scan.Records
