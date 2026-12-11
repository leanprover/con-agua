module

public import ConAgua.Rom.DataLit
public import ConAgua.Rom.Subst
public import ConAgua.Arena.IndIface
import all ConAgua.Arena.Rom
import all ConAgua.Arena.RomExpr
import all ConAgua.Arena.RomItems
import all ConAgua.Arena.RomLevel

@[expose] public section

/-!
# Reading the pin-data buffer in L (lane `romload`)

The checker reads its startup data and the `Nat`-operation pin variants from the pin-data buffer,
byte array `PB` (DESIGN.md, "The pin data as an input"):

* `pb_check()`: the buffer starts with the program's own `romData` (byte for byte; else abort).
  `check` calls it first; after it, `bs = romData ++ rest` for the buffer `bs`.
* The ROM readers (`rom_u64`, `rom_put`, `rom_name`, `rom_level`, `rom_levels`, `rom_expr`,
  `rom_items`) read `PB`: they are the ROM readers of `ConAgua/Arena/Rom*.lean` with every
  `rom.c8[i]` turned into `PB.u8[i]` (`FunDecl.toPB`; `rom_u64`, `rom_put` also read `len(PB.u8)`
  and are written out). Under `Prog.subPB bs` (`ConAgua/Rom/Subst.lean`) they are the ROM readers
  at `rom := bs` (`romProgPB_subPB`), so their proofs carry over.
* `intern_pin_sets(q)`: the variant list (`encPinSets`) at `q`, as the twin's `internPinSets`:
  per variant a 54-word `EREC` record (the eight pin handles, then the eight certificate lists as
  `EREC` slices `(off, len)`, then the eight type-pin lists as `EREC` slices `(off, len)` of `len`
  pairs `[name, type]`; then the literal certificates' fields: `String`'s and `String.ofList`'s
  pins at words `40`, `41`, the three certificate lists' slices at `42‥47`, the three type-pin
  lists' slices at `48‥53`, read in the twin's order (`internPinSetLits` after the eight lists,
  `internPinSetLitTypePins` last) by the same readers at shifted bases), the list of records an `EREC` slice whose offset and count are
  `CTL[150]`, `CTL[151]`. Every expression goes through `rom_expr` at a fresh memo (a pin, a type
  pin's type) or one memo per list (a certificate list), as `internExpr`/`internExprList`; a type
  pin's name through `rom_name`, as `internName`.
* `rom_pin_sets()`: that list, copied into `IW` (`checkDecl`'s `pins`; lane `decls2`'s
  `check_div_mod_pin_loop` reads it).
-/

namespace L

/-- A block's constant bytes `↦ PB`. -/
def BSrc.toPB : BSrc → BSrc
  | .arr a => .arr a
  | .rom _ => .arr L.Rom.PB

/-- `ldc _ i ↦ PB.u8[i]`: a ROM reader turned into a pin-data reader. -/
def Expr.toPB : Expr → Expr
  | .const w => .const w
  | .var x => .var x
  | .bin op a b => .bin op a.toPB b.toPB
  | .ld8 a i => .ld8 a i.toPB
  | .ld64 a i => .ld64 a i.toPB
  | .len8 a => .len8 a
  | .len64 a => .len64 a
  | .cmpw c a b => .cmpw c a.toPB b.toPB
  | .ldc _ i => .ld8 L.Rom.PB i.toPB
  | .glob g => .glob g
  | .ld64t a t i => .ld64t a t.toPB i.toPB
  | .len64t a t => .len64t a t.toPB
  | .ld8x8 b i => .ld8x8 b.toPB i.toPB
  | .ld32t a t i => .ld32t a t.toPB i.toPB
  | .ld32h a t i hi => .ld32h a t.toPB i.toPB hi

def WArr.toPB : WArr → WArr
  | .plain a => .plain a
  | .tier a t => .tier a t.toPB

def Cond.toPB : Cond → Cond
  | .cmp c a b => .cmp c a.toPB b.toPB
  | .and p q => .and p.toPB q.toPB
  | .or p q => .or p.toPB q.toPB
  | .not p => .not p.toPB

def Stmt.toPB : Stmt → Stmt
  | .skip => .skip
  | .set x e => .set x e.toPB
  | .st8 a i e => .st8 a i.toPB e.toPB
  | .st64 a i e => .st64 a i.toPB e.toPB
  | .seq s t => .seq s.toPB t.toPB
  | .ite c s t => .ite c.toPB s.toPB t.toPB
  | .while c s => .while c.toPB s.toPB
  | .brk => .brk
  | .ret es => .ret (es.map Expr.toPB)
  | .call xs f args => .call xs f (args.map Expr.toPB)
  | .abort e => .abort e.toPB
  | .gset g e => .gset g e.toPB
  | .st64t a t i e => .st64t a t.toPB i.toPB e.toPB
  | .copy64 d di s si n => .copy64 d.toPB di.toPB s.toPB si.toPB n.toPB
  | .copy8w d di s si n => .copy8w d.toPB di.toPB s.toPB si.toPB n.toPB
  | .scan8 x s i e c => .scan8 x s.toPB i.toPB e.toPB c
  | .st32t a t i e => .st32t a t.toPB i.toPB e.toPB

-- con-ron: none — the transform of a ROM reader into a pin-data reader (no twin)
def FunDecl.toPB (fd : FunDecl) : FunDecl := { fd with body := fd.body.toPB }

end L

namespace L.Rom

open L.Arena L.Ind

/-! ## The readers over `PB` -/

/-- `rom_u64(i)` over `PB`. -/
-- con-ron: none — the ROM reader (L has constant bytes where the twin has con-leche values)
@[no_expose] def romU64PB : FunDecl := lfn (i) locals (x) {
  if len(PB.u8) < i + 8 || i + 8 < i { abort };
  x := le64!(PB.u8, i);
  return x
}

/-- `rom_put(i, l)` over `PB`. -/
-- con-ron: none — the ROM reader (L has constant bytes where the twin has con-leche values)
@[no_expose] def romPutPB : FunDecl := lfn (i, l) locals (top, j, pt, pb, e) {
  if len(PB.u8) < i + l || i + l < i { abort };
  e := i + l;
  j := scan!(PB.u8, i, e, hiC);
  if j != e { abort };
  top := CTL.u64[0];
  pt := ⦃top⦄.tier;
  pb := ⦃top⦄.idx;
  if len(POOL⟨pt⟩) < pb { abort };
  if len(POOL⟨pt⟩) - pb < l { abort };
  copy!(POOL.u64⟨pt⟩, pb, PB.u8, i, l);
  CTL.u64[0] := top + l;
  return top
}

theorem romU64PB_subPB (bs : List UInt8) : romU64PB.subPB bs = romU64 bs := by rfl
theorem romPutPB_subPB (bs : List UInt8) : romPutPB.subPB bs = romPut bs := by rfl
theorem romName_subPB (bs : List UInt8) : (romName []).toPB.subPB bs = romName bs := by rfl
theorem romLevel_subPB (bs : List UInt8) : (romLevel []).toPB.subPB bs = romLevel bs := by rfl
theorem romExpr_subPB (bs : List UInt8) : (romExpr []).toPB.subPB bs = romExpr bs := by rfl
theorem romItems_subPB (bs : List UInt8) : (romItems []).toPB.subPB bs = romItems bs := by rfl

/-! ## `pb_check()` -/

/-- `pb_check()`: the buffer starts with `romData`. -/
-- con-ron: none — the pin-data buffer's header (the startup data the twin interns exactly)
@[no_expose] def pbCheck : FunDecl := lfn () locals (i) {
  if len(PB.u8) < len(romDataLit.c8) { abort };
  while i < len(romDataLit.c8) {
    if PB.u8[i] != romDataLit.c8[i] { abort };
    i += 1
  };
  return 0
}

/-! ## The variant list -/

/-- `rom_exprs_to(q, o, k)`: `k` expressions at the current memo, their handles to `EREC[o ‥]`;
the position after. -/
-- con-ron: ConRon/Arena/Intern.lean:54-56 ConRon.Arena.internExprList
-- con-ron: ConRon/Arena/Frontend/Readback.lean:263-269 ConRon.Arena.Frontend.internExprList
@[no_expose, l_impl ConRon.Arena.Frontend.internExprList ConRon.Arena.internExprList]
def romExprsTo : FunDecl := lfn (q, o, k) locals (h, r, ez) {
  if k == 0 { return q };
  (h, q) := call rom_expr(q);
  ez := call erec_put(o, h);
  r := call rom_exprs_to(q, o + 1, k - 1);
  return r
}

/-- `rom_pins_to(q, r, k)`: the variant's pins `k ‥ 7`, each at a fresh memo, to `EREC[r + k ‥]`. -/
-- con-ron: ConRon/Arena/Intern.lean:51-52 ConRon.Arena.internExpr
-- con-ron: CHANGED since 823dfc9b — below `ConRon.Arena.internPinSet`, `ConRon.Arena.internPinSetLits` changed; re-check the L code and its proofs, then delete this line
-- con-ron: ConRon/Arena/Frontend/Readback.lean:259-261 ConRon.Arena.Frontend.internExpr
-- con-ron: ConRon/Arena/NatOpPinSet.lean:138-163 ConRon.Arena.internPinSet
-- con-ron: CHANGED since 823dfc9b — `ConRon.Arena.internPinSet` changed; re-check the L code and its proofs, then delete this line
@[no_expose, l_impl ConRon.Arena.internPinSet ConRon.Arena.internExpr ConRon.Arena.Frontend.internExpr]
def romPinsTo : FunDecl := lfn (q, r, k) locals (z) {
  if k == 8 { return q };
  CTL.u64[132] := 0;
  z := call rset_clear();
  q := call rom_exprs_to(q, r + k, 1);
  z := call rom_pins_to(q, r, k + 1);
  return z
}

/-- `rom_lists_to(q, r, j)`: the variant's certificate lists `j ‥ 7`, each at a fresh memo, as
`EREC` slices whose offset and length go to `EREC[r + 8 + 2j]`, `EREC[r + 9 + 2j]`. -/
-- con-ron: ConRon/Arena/NatOpPinSet.lean:138-163 ConRon.Arena.internPinSet
-- con-ron: CHANGED since 823dfc9b — below `ConRon.Arena.internPinSet`, `ConRon.Arena.internPinSetLits` changed; re-check the L code and its proofs, then delete this line
-- con-ron: CHANGED since 823dfc9b — `ConRon.Arena.internPinSet` changed; re-check the L code and its proofs, then delete this line
@[no_expose, l_impl ConRon.Arena.internPinSet]
def romListsTo : FunDecl := lfn (q, r, j) locals (l, o, z, ez) {
  if j == 8 { return q };
  l := call rom_u64(q);
  o := call erec_alloc(l);
  ez := call erec_put(r + 8 + 2 * j, o);
  ez := call erec_put(r + 9 + 2 * j, l);
  CTL.u64[132] := 0;
  z := call rset_clear();
  q := call rom_exprs_to(q + 8, o, l);
  z := call rom_lists_to(q, r, j + 1);
  return z
}

/-- `rom_tpairs_to(q, o, k)`: `k` type pins, each its name, then its type at a fresh memo, to
`EREC[o + 2i]`, `EREC[o + 2i + 1]`; the position after. -/
-- con-ron: ConRon/Arena/NatOpPinSet.lean:75-83 ConRon.Arena.internTypePins
@[no_expose, l_impl ConRon.Arena.internTypePins]
def romTPairsTo : FunDecl := lfn (q, o, k) locals (h, z, ez) {
  if k == 0 { return q };
  (h, q) := call rom_name(q);
  ez := call erec_put(o, h);
  CTL.u64[132] := 0;
  z := call rset_clear();
  q := call rom_exprs_to(q, o + 1, 1);
  z := call rom_tpairs_to(q, o + 2, k - 1);
  return z
}

/-- `rom_tpins_to(q, r, j)`: the variant's type-pin lists `j ‥ 7`, each a fresh `EREC` slice of
pairs whose offset and length go to `EREC[r + 24 + 2j]`, `EREC[r + 25 + 2j]` (a count of `2^32`
or more aborts: the slice's size `2 * len` stays in a word). -/
-- con-ron: ConRon/Arena/NatOpPinSet.lean:97-118 ConRon.Arena.internPinSetTypePins
-- con-ron: CHANGED since 823dfc9b — `ConRon.Arena.internPinSetTypePins` changed; re-check the L code and its proofs, then delete this line
-- con-ron: CHANGED since 823dfc9b — below `ConRon.Arena.internPinSetTypePins`, `ConRon.Arena.internPinSetLitTypePins` changed; re-check the L code and its proofs, then delete this line
@[no_expose, l_impl ConRon.Arena.internPinSetTypePins]
def romTPinsTo : FunDecl := lfn (q, r, j) locals (l, o, z, ez) {
  if j == 8 { return q };
  l := call rom_u64(q);
  if 4294967296 <= l { abort };
  o := call erec_alloc(2 * l);
  ez := call erec_put(r + 24 + 2 * j, o);
  ez := call erec_put(r + 25 + 2 * j, l);
  q := call rom_tpairs_to(q + 8, o, l);
  z := call rom_tpins_to(q, r, j + 1);
  return z
}

/-- `rom_sets_to(q, o, k)`: `k` variants, the pointers to their records to `EREC[o ‥]`. A record's
literal certificates' fields are read by the pin, list and type-pin readers at shifted bases: the
two pins as pins `6‥7` of base `r + 34` (words `40`, `41`), the three lists as lists `5‥7` of base
`r + 24` (headers at `42‥47`), the three type-pin lists as lists `5‥7` of base `r + 14` (headers
at `48‥53`). -/
-- con-ron: ConRon/Arena/NatOpPinSet.lean:165-172 ConRon.Arena.internPinSets
@[no_expose] def romSetsTo : FunDecl := lfn (q, o, k) locals (r, z, ez) {
  if k == 0 { return q };
  r := call erec_alloc(54);
  q := call rom_pins_to(q, r, 0);
  q := call rom_lists_to(q, r, 0);
  q := call rom_pins_to(q, r + 34, 6);
  q := call rom_lists_to(q, r + 24, 5);
  q := call rom_tpins_to(q, r, 0);
  q := call rom_tpins_to(q, r + 14, 5);
  ez := call erec_put(o, r);
  z := call rom_sets_to(q, o + 1, k - 1);
  return z
}

/-- `intern_pin_sets(q)`: the variant count, then the variants; the list of records at
`CTL[150]` (offset) and `CTL[151]` (count). -/
-- con-ron: ConRon/Arena/NatOpPinSet.lean:165-172 ConRon.Arena.internPinSets
@[no_expose, l_impl ConRon.Arena.internPinSets]
def internPinSetsL : FunDecl := lfn (q) locals (c, o) {
  c := call rom_u64(q);
  o := call erec_alloc(c);
  CTL.u64[150] := o;
  CTL.u64[151] := c;
  q := call rom_sets_to(q + 8, o, c);
  return q
}

/-- `rom_pin_sets()`: the variant list, an `IW` slice of pointers to the records. -/
-- con-ron: none — the interned pin list `internAllPins` returns, read where `checkDecl` takes it
@[no_expose] def romPinSetsL : FunDecl := lfn () locals (o, l, q) {
  o := CTL.u64[150];
  l := CTL.u64[151];
  (q, l) := call er_to_iw(o, l);
  return (q, l)
}

/-- `intern_all_pins()` over the buffer: the memo reset, the startup walk's items at
`allPinsOff`, then the variant list right after them. The twin first writes the run's maximum
`Nat` size into the pins; the run's maximum is the default, which `intern_reserved_pins` wrote to
`PINS[72]` already, so there is nothing to write. -/
-- con-ron: ConRon/Arena/Checker.lean:130-168 ConRon.Arena.internAllPins
@[no_expose, l_impl ConRon.Arena.internAllPins]
def internAllPinsPB : FunDecl := lfn () locals (q, z) {
  CTL.u64[132] := 0;
  z := call rset_clear();
  q := call rom_items(⟪allPinsOff⟫);
  q := call intern_pin_sets(q);
  return 0
}

/-- The pin-data readers of the program (the ROM readers over `PB`, the pin-set readers, the
check), with the other functions the ROM readers call (the store's interners) left to the
program. -/
def romProgPB : Prog :=
  [("pb_check", pbCheck), ("rom_u64", romU64PB), ("rom_put", romPutPB),
   ("rom_name", (romName []).toPB), ("rom_level", (romLevel []).toPB),
   ("rom_expr", (romExpr []).toPB), ("rom_items", (romItems []).toPB),
   ("rom_exprs_to", romExprsTo), ("rom_pins_to", romPinsTo), ("rom_lists_to", romListsTo),
   ("rom_tpairs_to", romTPairsTo), ("rom_tpins_to", romTPinsTo),
   ("rom_sets_to", romSetsTo), ("intern_pin_sets", internPinSetsL), ("rom_pin_sets", romPinSetsL),
   ("intern_all_pins", internAllPinsPB),
   ("rset_find", memoFindG rsetSch), ("rset_put", memoPutG rsetSch), ("rset_clear", memoClearG rsetSch),
   ("rom_lit", romLit), ("memo_push", memoPush)]

end L.Rom
