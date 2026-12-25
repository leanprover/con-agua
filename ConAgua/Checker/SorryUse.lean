module

public import ConAgua.Checker.Prelude
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.Census.Attr
public import ConRon.Arena.Undeclared
import Std.WP.Triple.SpecLemmas
import all ConAgua.Checker.Hoist

@[expose] public section

/-!
# A use of `sorryAx` that nothing declares

A declared `sorryAx` installs nothing, so the check of a record that uses it cannot tell a declared
axiom (a decline) from an unknown constant (a reject). The records tell: `undeclared_sorry` looks
for a record that uses `sorryAx` where no earlier record declares it, and rejects. con-ron asks
this of a compared challenge before its side records are read (`firstUndeclaredSorry`: there a use
of `sorryAx` in a value makes a hole, which no check reads), and elsewhere only where a check
declined (`checkFailure`). L asks it once, on the prepared records, before any check
(docs/deviations.md D65).

**The constants of a record** come from the ground hoist's walk (`hoist_deps_of`,
`Checker/Hoist.lean`), which hands each to `hoist_note`; that pushes the ones the name index holds.
Here the index holds `sorryAx` alone, so the stack is empty after the walk exactly when the record
does not use it.
-/

namespace L.Checker

open L L.Arena L.Ind L.Front

/-! ## The records that are too early to use it

Only where L asks what con-ron asks a failed check alone (`undeclared_sorry(1)`), most of a stream is
passed over: an expression interned before the first `sorryAx` constant does not mention one, as the
nodes below it were interned before it. The stream's expression lines (`EID`, in order) up to that
constant give, per table, how many nodes that are at least (`IW[lm ‥ lm + 16)`, by tag). Nothing is
claimed where a record is passed over. -/

/-- `sorry_lines(sa, lm, i, n)`: the expression lines `i ‥ n` before the first constant named `sa`:
per tag the largest index, plus one, to `IW[lm ‥ lm + 16)`; `1` if there is such a constant. -/
-- con-ron: none — L passes over records that cannot use `sorryAx` (docs/deviations.md D65)
@[no_expose] def sorryLinesL : FunDecl := lfn (sa, lm, i, n) locals (h, g, t, x, r) {
  if n <= i { return 0 };
  h := (EID.u64[i >> 1] >> ((i & 1) << 5)) & 4294967295;
  g := ⟦h⟧.tag;
  x := ⟦h⟧.idx;
  if g == 3 {
    t := ⟦h⟧.tier;
    if CONST⟨t, x⟩.n == sa { return 1 }
  };
  if g == 4 { x := ⟦h⟧.aidx };
  if IW.u64[lm + g] <= x { IW.u64[lm + g] := x + 1 };
  r := call sorry_lines(sa, lm, i + 1, n);
  return r
}

/-- `sorry_early_e(e, lm)`: the expression `e` was interned before the first `sorryAx` constant. -/
-- con-ron: none — L passes over records that cannot use `sorryAx` (docs/deviations.md D65)
@[no_expose] def sorryEarlyEL : FunDecl := lfn (e, lm) locals (g, x) {
  g := ⟦e⟧.tag;
  x := ⟦e⟧.idx;
  if g == 4 { x := ⟦e⟧.aidx };
  if x < IW.u64[lm + g] { return 1 };
  return 0
}

/-- `sorry_early(x, lm)`: the type and the value of the record at `DECL[x ..]` were interned before the
first `sorryAx` constant (an inductive block: not answered). -/
-- con-ron: none — L passes over records that cannot use `sorryAx` (docs/deviations.md D65)
@[no_expose] def sorryEarlyL : FunDecl := lfn (x, lm) locals (k, r) {
  k := DECL.u64[x];
  if k == 6 { return 0 };
  r := call sorry_early_e(DECL.u64[x + 4], lm);
  if r == 0 { return 0 };
  if k == 1 || k == 5 { return 1 };
  r := call sorry_early_e(DECL.u64[x + 5], lm);
  return r
}

/-! ## The look -/

/-- `undeclared_sorry_go(sa, n, lm, tg, ws, k)`: the records `k ‥ n`: `0` when `sorryAx` (the name
`sa`) is declared, or the records end, before a record uses it; a reject at one that does. The
walk's targets are `IW[tg ‥ tg + 2)`, its stack `IW[ws]`. -/
-- con-ron: ConRon/Arena/Undeclared.lean:52-59 ConRon.Arena.firstUndeclaredSorryGo
-- con-ron: ConRon/Arena/Undeclared.lean:23-27 ConRon.Arena.declaresSorry
-- con-ron: ConRon/Arena/Undeclared.lean:31-35 ConRon.Arena.usesSorryAx
@[no_expose, l_impl ConRon.Arena.firstUndeclaredSorryGo ConRon.Arena.declaresSorry
  ConRon.Arena.usesSorryAx]
def undeclaredSorryGoL : FunDecl := lfn (sa, n, lm, tg, ws, k) locals (x, s, r) {
  if n <= k { return 0 };
  x := 1 + 8 * k;
  if DECL.u64[x] == 1 && DECL.u64[x + 1] == sa { return 0 };
  s := call sorry_early(x, lm);
  if s == 0 {
    s := call hoist_deps_of(2, 0, x, tg, ws, 0);
    if s != 0 { fail R_UNKNOWN_CONSTANT_SORRYAX }
  };
  r := call undeclared_sorry_go(sa, n, lm, tg, ws, k + 1);
  return r
}

/-- `undeclared_sorry(q)`: a reject when a record of `DECL` uses `sorryAx` and no earlier one
declares it; with `q ≠ 0` the records too early to use it are passed over (the last parse must be the
one whose records `DECL` holds; not when a line's number was out of order, `CTL[69]`). -/
-- con-ron: ConRon/Arena/Undeclared.lean:61-65 ConRon.Arena.firstUndeclaredSorry
-- con-ron: ConRon/Arena/Undeclared.lean:37-46 ConRon.Arena.undeclaredAt
@[no_expose, l_impl ConRon.Arena.firstUndeclaredSorry ConRon.Arena.undeclaredAt]
def undeclaredSorryL : FunDecl := lfn (q) locals (sa, lm, tg, ws, z) {
  sa := call pin_at(12);
  z := call hn_clear();
  z := call hoist_ins(sa, 1);
  lm := call iw_alloc(16);
  tg := call iw_alloc(2);
  ws := call iw_alloc(1);
  z := call hoist_zero(lm, 16, 0);
  if q != 0 && CTL.u64[69] == 0 {
    z := call sorry_lines(sa, lm, 0, CTL.u64[72]);
    if z == 0 { return 0 }
  };
  IW.u64[tg + 1] := 0;
  z := call undeclared_sorry_go(sa, DECL.u64[0], lm, tg, ws, 0);
  return 0
}

/-- This module's functions. -/
def sorryProg : Prog :=
  [("sorry_lines", sorryLinesL), ("sorry_early_e", sorryEarlyEL), ("sorry_early", sorryEarlyL),
   ("undeclared_sorry_go", undeclaredSorryGoL), ("undeclared_sorry", undeclaredSorryL)]

/-- Those in a program. -/
abbrev SorryProg (p : Prog) : Prop := ProgHas p sorryProg

end L.Checker
