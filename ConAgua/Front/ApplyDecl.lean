module

public import ConAgua.Front.ApplyExpr
import ConAgua.Arena.GrindAttr
import ConAgua.Census.Attr
import ConAgua.L.GrindAttr
public import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import Std.WP.Tactic
meta import ConAgua.Front.ApplyExpr
meta import ConAgua.Arena.GrindAttr
meta import ConAgua.Census.Attr
meta import ConAgua.L.GrindAttr
meta import Std.Tactic.BVDecide.Normalize.BitVec
meta import Std.Tactic.BVDecide.Normalize.Prop
meta import Std.WP.Tactic
import Std.WP.Triple.SpecLemmas

@[expose] public section

/-!
# Declaration lines into the parse state: `apply_decl`

con-ron's `processLineCoreD` (`proof/ConRon/Arena/Frontend/ExportC.lean:405`) reads a
declaration record's common data (`parseCVD`: the name, the type, the universe parameter names),
its value, and appends one `IDeclaration` to `StateD.decls`. Nothing is interned: the arena state
is unchanged. Here the declarations are two word arrays:

* `DECL` (67): word `0` is the number of records; record `i` is the eight words at `1 + 8 i`:
  kind (`1` axiom, `2` def, `3` thm, `4` opaque, `5` quot), name handle, the universe parameters'
  slice `(o, l)` of `DLP`, type handle, value handle (`0` without a value), hint kind / quot kind,
  regular height.
* `DLP` (68): word `0` is the number of words in use; words `1 + j` are name handles.

The functions:
* `lp_put(v)`: the universe parameter list whose `[` is at `v`, read again from the input (the
  traversal of `itemsN`, as `ls_put`), each item a name id looked up in `NID` (`name_get`: an
  unbound one is the twin's reject), the handle words appended to `DLP`; returns the slice
  `(top, count)`.
* `decl_kind(pl, hk, hn, flag)`: the record kind and its hint word, or `fail` where con-ron
  declines (an unsafe axiom or opaque, a definition whose safety is not `safe`) or fails (an
  unknown quotient kind), `abort` where the record is not applied here (`inductive`, a string
  with an escape).
* `decl_push(k, n, o, l, t, v, q, h)`: appends a record.
* `decl_cv(name, lps, type)`: con-ron's `parseCVD`, the name and type handles and the universe
  parameters' slice (`lp_put`).
* `apply_decl(pl, name, lps, type, value, hk, hn, flag)`: the fields of `DeclIface.lean`; in
  con-ron's order, `decl_cv` first, then `decl_kind` (its declines), the value, the push.

`lp_put`, `decl_cv`, `decl_kind` and `apply_decl` have unified models and one refinement each
(`lpPut_ref`, `declCv_ref`, `DeclCvRef.lean`; `declKind_ref`, `applyDecl_ref`,
`ApplyDLineRef.lean`). `decl_push` (outside the verdict closure) has an `Option` model (`pushW`)
and its spec here.
-/

set_option experimental.vcgen true

open Std.WP
open scoped Lean.Order
open L.Arena
open L.Scan.Utf8 (byteW)
open L.Scan.Leaves (numEndN)
open L.Front.Fields (rdNatN NONE itemsN itemsN_end itemsN_close itemsN_digit itemsN_noprog
  itemsN_other)

namespace L.Front

/-! ## `lp_put(v)` -/

def lpLoop : Stmt := lblk (v, i, top, cnt, c, e, x, h) {
  while 0 == 0 {
    if len(IN.u8) <= i { DLP.u64[0] := top + cnt; return (top, cnt) };
    c := IN.u8[i];
    if c == 93 { DLP.u64[0] := top + cnt; return (top, cnt) };
    if (48 <= c && c <= 57) || c == 45 {
      e := call num_end(i);
      if e <= i { DLP.u64[0] := top + cnt; return (top, cnt) };
      x := call read_nat(i, e);
      if x == 18446744073709551615 { abort R_LONG_NUMBER };
      h := call name_get(x);
      if len(DLP.u64) <= 1 + top + cnt { abort R_CAP_TABLE };
      DLP.u64[1 + top + cnt] := h;
      cnt += 1;
      i := e
    } else {
      i += 1
    }
  }
}

/-- con-ron: ConRon/Arena/Frontend/ExportC.lean:437-487 ConRon.Arena.Frontend.processLineCoreD -/
@[no_expose] def lpPut : FunDecl := lfn (v) locals (i, top, cnt, c, e, x, h) {
  if len(DLP.u64) == 0 { abort };
  top := DLP.u64[0];
  i := v + 1;
  ⟪lpLoop⟫;
  return (0, 0)
}

/-! ## `decl_kind`, `decl_push`, `apply_decl` -/

/-- con-ron: ConRon/Arena/Frontend/ExportC.lean:437-487 ConRon.Arena.Frontend.processLineCoreD -/
@[no_expose] def declKind : FunDecl := lfn (pl, hk, hn, flag) {
  if pl == 20 { if flag != 0 { if flag == 1 { fail R_UNSAFE_AXIOM_2 }; abort }; return (1, 0) };
  if pl == 21 {
    if flag != 1 { if flag == 2 { abort R_ESCAPED_STRING }; if flag == 0 { fail R_DEFINITION_WITH_SAFETY }; abort };
    if hk == 0 || 3 < hk { abort };
    if hk == 3 && hn == 18446744073709551615 { abort };
    return (2, hk)
  };
  if pl == 22 { return (3, 0) };
  if pl == 23 { if flag != 0 { if flag == 1 { fail R_UNSAFE_OPAQUE_DECLARATION }; abort }; return (4, 0) };
  if pl == 24 {
    if flag == 5 { abort R_ESCAPED_STRING }; if flag == 0 { fail R_UNKNOWN_QUOTIENT_KIND }; if 4 < flag { abort };
    return (5, flag)
  };
  abort
}

/-- con-ron: ConRon/Arena/Frontend/ExportC.lean:437-487 ConRon.Arena.Frontend.processLineCoreD -/
@[no_expose] def declPush : FunDecl := lfn (k, n, o, l, t, v, q, h) locals (c, x) {
  if len(DECL.u64) == 0 { abort };
  c := DECL.u64[0];
  if 1152921504606846976 <= c { abort R_CAP_WORD };
  x := 1 + c * 8;
  if len(DECL.u64) < x + 8 { abort R_CAP_TABLE };
  DECL.u64[x] := k;
  DECL.u64[x + 1] := n;
  DECL.u64[x + 2] := o;
  DECL.u64[x + 3] := l;
  DECL.u64[x + 4] := t;
  DECL.u64[x + 5] := v;
  DECL.u64[x + 6] := q;
  DECL.u64[x + 7] := h;
  DECL.u64[0] := c + 1;
  return 0
}

/-- The eight words of a record written at `x`. -/
def recM (m : Mem) (x k n o l t v q h : Word) : Mem :=
  ((((((((m.set64 DECL x k).set64 DECL (x + 1) n).set64 DECL (x + 2) o).set64 DECL (x + 3) l).set64
    DECL (x + 4) t).set64 DECL (x + 5) v).set64 DECL (x + 6) q).set64 DECL (x + 7) h)

/-- The model of `decl_push`. -/
def pushW (m : Mem) (k n o l t v q h : Word) : Option Mem :=
  if m.len64 DECL = 0 then none
  else if 1152921504606846976 ≤ rdW (m.arr64 DECL) 0 then none
  else if m.len64 DECL < 1 + rdW (m.arr64 DECL) 0 * 8 + 8 then none
  else some ((recM m (1 + rdW (m.arr64 DECL) 0 * 8) k n o l t v q h).set64 DECL 0
    (rdW (m.arr64 DECL) 0 + 1))

/-- con-ron: ConRon/Arena/Frontend/ExportC.lean:437-487 ConRon.Arena.Frontend.processLineCoreD -/
@[no_expose] def declCv : FunDecl := lfn (name, lps, type) locals (n, t, o, l) {
  n := call name_get(name);
  t := call expr_get(type);
  (o, l) := call lp_put(lps);
  return (n, t, o, l)
}

/-- con-ron: ConRon/Arena/Frontend/ExportC.lean:437-487 ConRon.Arena.Frontend.processLineCoreD -/
@[no_expose, l_impl ConRon.Arena.Frontend.processLineCoreD]
def applyDecl : FunDecl :=
    lfn (pl, name, lps, type, value, hk, hn, flag) locals (n, t, o, l, k, q, v, z) {
  (n, t, o, l) := call decl_cv(name, lps, type);
  (k, q) := call decl_kind(pl, hk, hn, flag);
  if k == 2 || k == 3 || k == 4 { v := call expr_get(value) } else { v := 0 };
  z := call decl_push(k, n, o, l, t, v, q, hn);
  return 0
}

/-! ## The program -/

/-- The declaration functions with everything they call, on top of `exprProg`. -/
def declProg : Prog := exprProg ++
  [("lp_put", lpPut), ("decl_kind", declKind), ("decl_push", declPush), ("decl_cv", declCv),
   ("apply_decl", applyDecl)]

/-- Every word array of the front end's layout (`POOL`‥`Front.EIDS`) 128 words (all zero), the input `[0, 1]`. -/
def declMem : Mem :=
  (Mem.ofWords (ArrTable.zeroWords (checkerArrays.filter (·.id ≤ Front.EIDS)) fun _ => 128)).putBytes IN "[0, 1]".toUTF8.data

/-- Run the calls in turn; the results. -/
def declRuns (m : Mem) : List (FnName × List Word) → Option (List (List Word))
  | [] => some []
  | (f, vs) :: xs => match run declProg 400 f vs m with
    | .ok (r, m') => (declRuns m' xs).map (r :: ·)
    | .error _ => none

/-- The final memory of the calls. -/
def declFinal (m : Mem) : List (FnName × List Word) → Option Mem
  | [] => some m
  | (f, vs) :: xs => match run declProg 400 f vs m with
    | .ok (_, m') => declFinal m' xs
    | .error _ => none

/- Name 1 = `abc`; expression 0 = `sort 0`; an axiom `abc.{anon, abc}` (universe list `[0, 1]` at
input position 0) of type 0, then a regular definition of height 7: the two records and the
universe parameter words. -/
#guard (declFinal declMem
  [("front_init", []), ("str_put", [0, 3]), ("apply_nstr", [1, 0, 0, 3]),
   ("apply_expr", [9, 0, 0, 0, 0]),
   ("apply_decl", [20, 1, 0, 0, 0, 0, 0, 0]), ("apply_decl", [21, 1, 0, 0, 0, 3, 7, 1])]).map
  (fun m => ((m.arr64 DECL).extract 0 17, (m.arr64 DLP).extract 0 5)) ==
  some (#[2, 1, 0x04000000, 0, 2, 0x08000000, 0, 0, 0, 2, 0x04000000, 2, 2, 0x08000000, 0x08000000, 3, 7],
    #[4, 0, 0x04000000, 0, 0x04000000])

/- An unsafe axiom aborts; a definition that is not `safe` aborts; an unbound type aborts;
`inductive` aborts. -/
#guard (declRuns declMem [("front_init", []), ("apply_expr", [9, 0, 0, 0, 0]),
  ("apply_decl", [20, 0, 0, 0, 0, 0, 0, 1])]).isNone
#guard (declRuns declMem [("front_init", []), ("apply_expr", [9, 0, 0, 0, 0]),
  ("apply_decl", [21, 0, 0, 0, 0, 1, 0, 0])]).isNone
#guard (declRuns declMem [("front_init", []), ("apply_decl", [22, 0, 0, 0, 0, 0, 0, 0])]).isNone
#guard (declRuns declMem [("front_init", []), ("apply_expr", [9, 0, 0, 0, 0]),
  ("apply_decl", [25, 0, 0, 0, 0, 0, 0, 0])]).isNone

/-! ## The specs -/

/-- Every function the declaration functions call, at its name in `p`. -/
structure DeclLookups (p : Prog) : Prop where
  expr : ExprLookups p
  lp_put : p.lookup "lp_put" = some lpPut
  decl_kind : p.lookup "decl_kind" = some declKind
  decl_push : p.lookup "decl_push" = some declPush
  decl_cv : p.lookup "decl_cv" = some declCv
  apply_decl : p.lookup "apply_decl" = some applyDecl

section specs
variable (p : Prog) (hE : DeclLookups p)
include hE

theorem declPush_spec (n : Nat) (s₀ : St) (k nm o l t v q h : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "decl_push" [k, nm, o, l, t, v, q, h]
    ⦃fun _ s' => LocEq s' s₀ ∧ pushW s₀.mem k nm o l t v q h = some s'.mem; ⊤⦄ := by
  rw [invoke_eq _ hE.decl_push]
  simp only [callFn, declPush]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym (gen := 24) only [lang_grind, arena_grind] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, ld64, st64] <;> finish [pushW, recM]

end specs

end L.Front
