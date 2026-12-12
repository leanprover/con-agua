module

import ConAgua.L.VcSubst
meta import ConAgua.L.Semantics
public import ConAgua.Scan.Records
import ConAgua.Census.Attr
import ConAgua.Front.Preserve
import ConAgua.L.GrindAttr
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import Std.WP.Tactic
import Std.WP.Triple.SpecLemmas
import ConAgua.L.For
import all ConAgua.Scan.Records

@[expose] public section

/-!
# The record loops: specs

Each record scanner of `ConAgua.Scan.Records` against the generic model `objN` of
`ConAgua.Scan.Member` (moved out of `Records.lean`, which keeps the L code and the models).
-/

set_option experimental.vcgen true

open Std.WP
open scoped Lean.Order

namespace L.Scan.Records

open L.Scan.Member
open L.Scan.Values

attribute [local lang_grind] boolEndN

/-! ## The record loops, generically

Every record loop is `objLoop mask disp` (`*Loop_eq`, by `rfl`; the L code is unchanged): the
members of an object, and a key dispatch `disp` whose arms are of four kinds (`armSlot`,
`armList`, `armBool`, `armOne f`). Each kind has one spec (`arm*_spec`), the dispatch one spec
by induction over its arms (`dispOf_spec`), and the loop one spec against `objN`
(`objLoop_spec`). A record loop's spec is `objLoop_spec` with its arms (one `sym … finish`
proof over all eleven keys took 26 s; now a record takes well under a second). -/

/-- The arm of a key read by `slot_nat`. -/
def armSlot (B : Word) : Stmt :=
  (Stmt.ite (Cond.cmp Cmp.ne (Expr.bin BinOp.and (Expr.var 2) (Expr.const B)) (Expr.const 0))
      (Stmt.ret [Expr.const 0]) Stmt.skip).seq
    ((Stmt.call [7] "slot_nat" [Expr.var 4, Expr.var 6]).seq
      ((Stmt.ite (Cond.cmp Cmp.eq (Expr.var 7) (Expr.const 0)) (Stmt.ret [Expr.const 0]) Stmt.skip).seq
        (Stmt.set 2 (Expr.bin BinOp.or (Expr.var 2) (Expr.const B)))))

/-- The arm of a key read by a one-result scanner `f`. -/
def armOne (f : FnName) (B : Word) : Stmt :=
  (Stmt.ite (Cond.cmp Cmp.ne (Expr.bin BinOp.and (Expr.var 2) (Expr.const B)) (Expr.const 0))
      (Stmt.ret [Expr.const 0]) Stmt.skip).seq
    ((Stmt.call [7] f [Expr.var 6]).seq
      ((Stmt.ite (Cond.cmp Cmp.eq (Expr.var 7) (Expr.const 0)) (Stmt.ret [Expr.const 0]) Stmt.skip).seq
        ((Stmt.ite (Cond.cmp Cmp.ule (Expr.var 7) (Expr.var 4)) (Stmt.ret [Expr.const 0]) Stmt.skip).seq
          (Stmt.set 2 (Expr.bin BinOp.or (Expr.var 2) (Expr.const B))))))

/-- The arm of a key read by `f`, a scanner of a string (`scan_string`, or a spelling's
`scan_binder_info`/`scan_hints`): a string that is no `String` ends the loop with its code
(`L.Scan.IsBad`). -/
def armStr (f : FnName) (B : Word) : Stmt :=
  (Stmt.ite (Cond.cmp Cmp.ne (Expr.bin BinOp.and (Expr.var 2) (Expr.const B)) (Expr.const 0))
      (Stmt.ret [Expr.const 0]) Stmt.skip).seq
    ((Stmt.call [7] f [Expr.var 6]).seq
      ((Stmt.ite (Cond.cmp Cmp.eq (Expr.var 7) (Expr.const 0)) (Stmt.ret [Expr.const 0]) Stmt.skip).seq
        ((Stmt.ite (Cond.cmp Cmp.ule (Expr.const 18446744073709551613) (Expr.var 7))
            (Stmt.ret [Expr.var 7]) Stmt.skip).seq
          ((Stmt.ite (Cond.cmp Cmp.ule (Expr.var 7) (Expr.var 4)) (Stmt.ret [Expr.const 0]) Stmt.skip).seq
            (Stmt.set 2 (Expr.bin BinOp.or (Expr.var 2) (Expr.const B)))))))

/-- The arm of a key read by `scan_nat_list`. -/
def armList (B : Word) : Stmt :=
  (Stmt.ite (Cond.cmp Cmp.ne (Expr.bin BinOp.and (Expr.var 2) (Expr.const B)) (Expr.const 0))
      (Stmt.ret [Expr.const 0]) Stmt.skip).seq
    ((Stmt.call [7, 9] "scan_nat_list" [Expr.var 6]).seq
      ((Stmt.ite (Cond.cmp Cmp.eq (Expr.var 7) (Expr.const 0)) (Stmt.ret [Expr.const 0]) Stmt.skip).seq
        ((Stmt.ite (Cond.cmp Cmp.ule (Expr.var 7) (Expr.var 4)) (Stmt.ret [Expr.const 0]) Stmt.skip).seq
          (Stmt.set 2 (Expr.bin BinOp.or (Expr.var 2) (Expr.const B))))))

/-- The arm of a key read by `scan_bool`. -/
def armBool (B : Word) : Stmt :=
  (Stmt.ite (Cond.cmp Cmp.ne (Expr.bin BinOp.and (Expr.var 2) (Expr.const B)) (Expr.const 0))
      (Stmt.ret [Expr.const 0]) Stmt.skip).seq
    ((Stmt.call [8, 9, 7] "scan_bool" [Expr.var 6]).seq
      ((Stmt.ite (Cond.cmp Cmp.eq (Expr.var 8) (Expr.const 0)) (Stmt.ret [Expr.const 0]) Stmt.skip).seq
        ((Stmt.ite (Cond.cmp Cmp.ule (Expr.var 7) (Expr.var 4)) (Stmt.ret [Expr.const 0]) Stmt.skip).seq
          (Stmt.set 2 (Expr.bin BinOp.or (Expr.var 2) (Expr.const B))))))

/-- The record loop with closing mask `mask` and key dispatch `disp`. -/
def objLoop (mask : Word) (disp : Stmt) : Stmt :=
  Stmt.while (Cond.cmp Cmp.eq (Expr.const 0) (Expr.const 0))
    ((Stmt.call [3, 4, 1, 5, 6] "next_member" [Expr.var 0, Expr.var 1]).seq
      ((Stmt.ite (Cond.cmp Cmp.eq (Expr.var 3) (Expr.const 0)) (Stmt.ret [Expr.const 0]) Stmt.skip).seq
        ((Stmt.ite (Cond.cmp Cmp.eq (Expr.var 3) (Expr.const 1))
              ((Stmt.ite ((Cond.cmp Cmp.ne (Expr.var 1) (Expr.const 0)).and
                    (Cond.cmp Cmp.ne (Expr.var 2) (Expr.const 0))) (Stmt.ret [Expr.const 0]) Stmt.skip).seq
                ((Stmt.ite (Cond.cmp Cmp.ne (Expr.bin BinOp.and (Expr.var 2) (Expr.const mask))
                      (Expr.const mask)) (Stmt.ret [Expr.const 0]) Stmt.skip).seq
                  (Stmt.ret [Expr.bin BinOp.add (Expr.var 4) (Expr.const 1)])))
              Stmt.skip).seq
          (disp.seq ((Stmt.set 0 (Expr.var 7)).seq (Stmt.set 1 (Expr.const 0)))))))

/-- The key dispatch: the arm of the first listed key equal to `k`, else `return 0`. -/
def dispOf : List (Word × Stmt) → Stmt
  | [] => Stmt.ret [Expr.const 0]
  | (k, a) :: l => Stmt.ite (Cond.cmp Cmp.eq (Expr.var 5) (Expr.const k)) a (dispOf l)

/-- A key is accepted: it is known (`B ≠ 0`), not seen, its value is no bad string (for a string
key, a bit of `sm`), and its value moves past the key. -/
def ObjOk (seen B sm ks e : Word) : Prop :=
  B ≠ 0 ∧ seen &&& B = 0 ∧ ¬ (B &&& sm ≠ 0 ∧ IsBad e) ∧ ks < e

/-- What a key that is not accepted ends the loop with: the code of a bad string (`objN`), else
`0`. -/
def ObjFail (seen B sm e : Word) : Word :=
  if B ≠ 0 ∧ seen &&& B = 0 ∧ B &&& sm ≠ 0 ∧ IsBad e then e else 0

/-- What an arm (and the dispatch) does from `s₁`: the value `e` and bit `B` of the key (a string
key if `B &&& sm ≠ 0`). -/
def ObjArmPost (e B sm : Word) (s₁ : St) (r : Sig) (s' : St) : Prop :=
  s'.mem = s₁.mem ∧ r ≠ .brk ∧
  (r = .normal → s'.loc 7 = e ∧ s'.loc 2 = (s₁.loc 2 ||| B) ∧ ObjOk (s₁.loc 2) B sm (s₁.loc 4) e) ∧
  (r ≠ .normal → r.retOr [0] = [ObjFail (s₁.loc 2) B sm e] ∧ ¬ ObjOk (s₁.loc 2) B sm (s₁.loc 4) e)


/-- The key dispatch `disp` reads the key's value with `val` and sets its bit `bit` (the string
keys' bits in `sm`). -/
def DispOK (p : Prog) (b : Array UInt8) (bit : Word → Word) (val : Word → Word → Word → Word)
    (sm : Word) (disp : Stmt) : Prop :=
  ∀ (n : Nat) (s₁ : St),
    ⦃fun s => s = s₁ ∧ s.mem.arr8 IN = b ∧ (s.loc 6).toNat ≤ b.size⦄
    step p (exec p n) disp
    ⦃fun r s' => ObjArmPost (val (s₁.loc 5) (s₁.loc 4) (s₁.loc 6)) (bit (s₁.loc 5)) sm s₁ r s'; ⊤⦄

/-- An arm `a` reads the value `e ks v` and sets the bit `B`. -/
def ArmOK (p : Prog) (b : Array UInt8) (a : Stmt) (e : Word → Word → Word) (B sm : Word) : Prop :=
  ∀ (n : Nat) (s₁ : St),
    ⦃fun s => s = s₁ ∧ s.mem.arr8 IN = b ∧ (s.loc 6).toNat ≤ b.size⦄
    step p (exec p n) a
    ⦃fun r s' => ObjArmPost (e (s₁.loc 4) (s₁.loc 6)) B sm s₁ r s'; ⊤⦄

/-- Every arm of the list reads its key's value and sets its key's bit. -/
def ArmsOK (p : Prog) (b : Array UInt8) (bit : Word → Word) (val : Word → Word → Word → Word)
    (sm : Word) : List (Word × Stmt) → Prop
  | [] => True
  | (k, a) :: l => ArmOK p b a (val k) (bit k) sm ∧ ArmsOK p b bit val sm l

/-- The key dispatch of `strNameLoop`. -/
def strNameDisp : Stmt := dispOf [
  (53, armSlot 1),
  (62, armStr "scan_string" 2)]

theorem strNameLoop_eq : strNameLoop = objLoop 3 strNameDisp := rfl

/-- The key dispatch of `numNameLoop`. -/
def numNameDisp : Stmt := dispOf [
  (20, armSlot 1),
  (53, armSlot 2)]

theorem numNameLoop_eq : numNameLoop = objLoop 3 numNameDisp := rfl

/-- The key dispatch of `appLoop`. -/
def appDisp : Stmt := dispOf [
  (3, armSlot 1),
  (14, armSlot 2)]

theorem appLoop_eq : appLoop = objLoop 3 appDisp := rfl

/-- The key dispatch of `binderLoop`. -/
def binderDisp : Stmt := dispOf [
  (5, armStr "scan_binder_info" 1),
  (6, armSlot 2),
  (40, armSlot 4),
  (67, armSlot 8)]

theorem binderLoop_eq : binderLoop = objLoop 15 binderDisp := rfl

/-- The key dispatch of `letELoop`. -/
def letEDisp : Stmt := dispOf [
  (6, armSlot 1),
  (40, armSlot 2),
  (43, armBool 4),
  (67, armSlot 8),
  (71, armSlot 16)]

theorem letELoop_eq : letELoop = objLoop 27 letEDisp := rfl

/-- The key dispatch of `constELoop`. -/
def constEDisp : Stmt := dispOf [
  (40, armSlot 1),
  (70, armList 2)]

theorem constELoop_eq : constELoop = objLoop 3 constEDisp := rfl

/-- The key dispatch of `projLoop`. -/
def projDisp : Stmt := dispOf [
  (21, armSlot 1),
  (64, armSlot 2),
  (68, armSlot 4)]

theorem projLoop_eq : projLoop = objLoop 7 projDisp := rfl

/-- The key dispatch of `ruleLoop`. -/
def ruleDisp : Stmt := dispOf [
  (11, armSlot 1),
  (42, armSlot 2),
  (58, armSlot 4)]

theorem ruleLoop_eq : ruleLoop = objLoop 7 ruleDisp := rfl

/-- The key dispatch of `indRecLoop`. -/
def indRecDisp : Stmt := dispOf [
  (1, armList 1),
  (32, armBool 2),
  (33, armBool 4),
  (37, armList 8),
  (40, armSlot 16),
  (46, armSlot 32),
  (47, armSlot 64),
  (48, armSlot 128),
  (50, armSlot 256),
  (59, armOne "scan_rules" 512),
  (67, armSlot 1024)]

theorem indRecLoop_eq : indRecLoop = objLoop 2047 indRecDisp := rfl

/-- The key dispatch of `indTypeLoop`. -/
def indTypeDisp : Stmt := dispOf [
  (1, armList 1),
  (12, armList 2),
  (16, armBool 16384),
  (17, armBool 32768),
  (18, armBool 8192),
  (28, armBool 2048),
  (29, armBool 4096),
  (30, armBool 4),
  (31, armBool 8),
  (32, armBool 16),
  (37, armList 32),
  (40, armSlot 64),
  (46, armSlot 128),
  (49, armSlot 256),
  (50, armSlot 512),
  (67, armSlot 1024)]

theorem indTypeLoop_eq : indTypeLoop = objLoop 2039 indTypeDisp := rfl

/-- The key dispatch of `indCtorLoop`. -/
def indCtorDisp : Stmt := dispOf [
  (9, armSlot 1),
  (26, armSlot 2),
  (32, armBool 4),
  (37, armList 8),
  (40, armSlot 16),
  (45, armSlot 32),
  (50, armSlot 64),
  (67, armSlot 128)]

theorem indCtorLoop_eq : indCtorLoop = objLoop 252 indCtorDisp := rfl

/-- The key dispatch of `axiomDLoop`. -/
def axiomDDisp : Stmt := dispOf [
  (32, armBool 1),
  (37, armList 2),
  (40, armSlot 4),
  (67, armSlot 8)]

theorem axiomDLoop_eq : axiomDLoop = objLoop 15 axiomDDisp := rfl

/-- The key dispatch of `defDLoop`. -/
def defDDisp : Stmt := dispOf [
  (1, armList 1),
  (19, armStr "scan_hints" 2),
  (37, armList 4),
  (40, armSlot 8),
  (60, armStr "scan_string" 16),
  (67, armSlot 32),
  (71, armSlot 64)]

theorem defDLoop_eq : defDLoop = objLoop 124 defDDisp := rfl

/-- The key dispatch of `thmDLoop`. -/
def thmDDisp : Stmt := dispOf [
  (1, armList 1),
  (37, armList 2),
  (40, armSlot 4),
  (67, armSlot 8),
  (71, armSlot 16)]

theorem thmDLoop_eq : thmDLoop = objLoop 30 thmDDisp := rfl

/-- The key dispatch of `opaqueDLoop`. -/
def opaqueDDisp : Stmt := dispOf [
  (1, armList 1),
  (32, armBool 2),
  (37, armList 4),
  (40, armSlot 8),
  (67, armSlot 16),
  (71, armSlot 32)]

theorem opaqueDLoop_eq : opaqueDLoop = objLoop 62 opaqueDDisp := rfl

/-- The key dispatch of `quotDLoop`. -/
def quotDDisp : Stmt := dispOf [
  (34, armStr "scan_string" 1),
  (37, armList 2),
  (40, armSlot 4),
  (67, armSlot 8)]

theorem quotDLoop_eq : quotDLoop = objLoop 15 quotDDisp := rfl

/-- The key dispatch of `indDLoop`. -/
def indDDisp : Stmt := dispOf [
  (1, armList 1),
  (12, armOne "scan_ind_ctors" 2),
  (32, armBool 4),
  (56, armOne "scan_ind_recs" 8),
  (69, armOne "scan_ind_types" 16)]

theorem indDLoop_eq : indDLoop = objLoop 26 indDDisp := rfl

/-! ### The generic specs

Over the callees' specs, as hypotheses (each record's spec passes the ones it has). -/

section generic
variable (p : Prog) (b : Array UInt8)

/-- `slot_nat`'s spec. -/
def SlotSpec : Prop := ∀ (n : Nat) (s₀ : St), s₀.mem.arr8 IN = b → ∀ (ks v : Word), v.toNat ≤ b.size →
  ⦃fun s => s = s₀⦄ invoke p (exec p n) "slot_nat" [ks, v] ⦃fun r s' => s' = s₀ ∧ r = [slotNatN b ks v]; ⊤⦄

/-- `scan_nat_list`'s spec. -/
def ListSpec : Prop := ∀ (n : Nat) (s₀ : St), s₀.mem.arr8 IN = b → ∀ i : Word,
  ⦃fun s => s = s₀⦄ invoke p (exec p n) "scan_nat_list" [i]
  ⦃fun r s' => s' = s₀ ∧ r = [(natListEntryN b i).1, (natListEntryN b i).2]; ⊤⦄

/-- `scan_bool`'s spec. -/
def BoolSpec : Prop := ∀ (n : Nat) (s₀ : St), s₀.mem.arr8 IN = b → ∀ i : Word, i.toNat + 5 < 2 ^ 64 →
  ⦃fun s => s = s₀⦄ invoke p (exec p n) "scan_bool" [i]
  ⦃fun r s' => s' = s₀ ∧ r = L.Scan.Lit.encBool (L.Scan.Lit.scanBoolN b i.toNat) i; ⊤⦄

/-- A one-result scanner's spec: `f` answers `fN`. -/
def OneSpec (f : FnName) (fN : Word → Word) : Prop := ∀ (n : Nat) (s₀ : St), s₀.mem.arr8 IN = b → ∀ i : Word,
  ⦃fun s => s = s₀⦄ invoke p (exec p n) f [i] ⦃fun r s' => s' = s₀ ∧ r = [fN i]; ⊤⦄

/-- `next_member`'s spec. -/
def NextSpec : Prop := ∀ (n : Nat) (s₀ : St), s₀.mem.arr8 IN = b → ∀ (i w : Word),
  ⦃fun s => s = s₀⦄ invoke p (exec p n) "next_member" [i, w]
  ⦃fun r s' => s' = s₀ ∧ r = [(nextMemberN b i w).tag, (nextMemberN b i w).pos,
    (nextMemberN b i w).w, (nextMemberN b i w).key, (nextMemberN b i w).val]; ⊤⦄

theorem armSlot_spec (hS : SlotSpec p b) (B sm : Word) (hB : B ≠ 0) (hBs : B &&& sm = 0) (n : Nat)
    (s₁ : St) :
    ⦃fun s => s = s₁ ∧ s.mem.arr8 IN = b ∧ (s.loc 6).toNat ≤ b.size⦄
    step p (exec p n) (armSlot B)
    ⦃fun r s' => ObjArmPost (slotNatN b (s₁.loc 4) (s₁.loc 6)) B sm s₁ r s'; ⊤⦄ := by
  dsimp only [armSlot]
  vcgen [step, L.evalE_spec, L.evalC_spec, evalArgs, setLoc, setLocs, hS n]
  all_goals vc_subst
  all_goals subst_vars
  all_goals try rfl
  all_goals simp only [Cond.pval, Expr.pval, St.setLoc_loc, St.setLocs_nil, St.setLocs_cons,
      List.headD_cons, List.tail_cons, Cmp.eval, BinOp.eval, beq_iff_eq, bne_iff_ne, ne_eq,
      Nat.reduceEqDiff, reduceIte] at *
  all_goals grind [lang_grind, ObjArmPost, ObjOk, ObjFail]

theorem armOne_spec (f : FnName) (fN : Word → Word) (hf : OneSpec p b f fN)
    (B sm : Word) (hB : B ≠ 0) (hBs : B &&& sm = 0) (n : Nat) (s₁ : St) :
    ⦃fun s => s = s₁ ∧ s.mem.arr8 IN = b ∧ (s.loc 6).toNat ≤ b.size⦄
    step p (exec p n) (armOne f B)
    ⦃fun r s' => ObjArmPost (fN (s₁.loc 6)) B sm s₁ r s'; ⊤⦄ := by
  dsimp only [armOne]
  vcgen [step, L.evalE_spec, L.evalC_spec, evalArgs, setLoc, setLocs, hf n]
  all_goals vc_subst
  all_goals subst_vars
  all_goals try rfl
  all_goals simp only [Cond.pval, Expr.pval, St.setLoc_loc, St.setLocs_nil, St.setLocs_cons,
      List.headD_cons, List.tail_cons, Cmp.eval, BinOp.eval, beq_iff_eq, bne_iff_ne, ne_eq,
      Nat.reduceEqDiff, reduceIte] at *
  all_goals grind [lang_grind, ObjArmPost, ObjOk, ObjFail]

theorem armStr_spec (f : FnName) (fN : Word → Word) (hf : OneSpec p b f fN)
    (B sm : Word) (hB : B ≠ 0) (hBs : B &&& sm ≠ 0) (n : Nat) (s₁ : St) :
    ⦃fun s => s = s₁ ∧ s.mem.arr8 IN = b ∧ (s.loc 6).toNat ≤ b.size⦄
    step p (exec p n) (armStr f B)
    ⦃fun r s' => ObjArmPost (fN (s₁.loc 6)) B sm s₁ r s'; ⊤⦄ := by
  dsimp only [armStr]
  vcgen [step, L.evalE_spec, L.evalC_spec, evalArgs, setLoc, setLocs, hf n]
  all_goals vc_subst
  all_goals subst_vars
  all_goals try rfl
  all_goals simp only [Cond.pval, Expr.pval, St.setLoc_loc, St.setLocs_nil, St.setLocs_cons,
      List.headD_cons, List.tail_cons, Cmp.eval, BinOp.eval, beq_iff_eq, bne_iff_ne, ne_eq,
      Nat.reduceEqDiff, reduceIte] at *
  all_goals grind [lang_grind, ObjArmPost, ObjOk, ObjFail, IsBad, badSurW, badHexW]

theorem armList_spec (hL : ListSpec p b) (B sm : Word) (hB : B ≠ 0) (hBs : B &&& sm = 0) (n : Nat)
    (s₁ : St) :
    ⦃fun s => s = s₁ ∧ s.mem.arr8 IN = b ∧ (s.loc 6).toNat ≤ b.size⦄
    step p (exec p n) (armList B)
    ⦃fun r s' => ObjArmPost (natListEntryN b (s₁.loc 6)).1 B sm s₁ r s'; ⊤⦄ := by
  dsimp only [armList]
  vcgen [step, L.evalE_spec, L.evalC_spec, evalArgs, setLoc, setLocs, hL n]
  all_goals vc_subst
  all_goals subst_vars
  all_goals try rfl
  all_goals simp only [Cond.pval, Expr.pval, St.setLoc_loc, St.setLocs_nil, St.setLocs_cons,
      List.headD_cons, List.tail_cons, Cmp.eval, BinOp.eval, beq_iff_eq, bne_iff_ne, ne_eq,
      Nat.reduceEqDiff, reduceIte] at *
  all_goals grind [lang_grind, ObjArmPost, ObjOk, ObjFail]

theorem armBool_spec (hb : b.size < 2 ^ 63) (hB' : BoolSpec p b) (B sm : Word) (hB : B ≠ 0)
    (hBs : B &&& sm = 0) (n : Nat) (s₁ : St) :
    ⦃fun s => s = s₁ ∧ s.mem.arr8 IN = b ∧ (s.loc 6).toNat ≤ b.size⦄
    step p (exec p n) (armBool B)
    ⦃fun r s' => ObjArmPost (boolEndN b (s₁.loc 6)) B sm s₁ r s'; ⊤⦄ := by
  dsimp only [armBool]
  vcgen [step, L.evalE_spec, L.evalC_spec, evalArgs, setLoc, setLocs, hB' n]
  all_goals vc_subst
  all_goals subst_vars
  all_goals try rfl
  all_goals simp only [Cond.pval, Expr.pval, St.setLoc_loc, St.setLocs_nil, St.setLocs_cons,
      Cmp.eval, BinOp.eval, beq_iff_eq, bne_iff_ne, ne_eq, Nat.reduceEqDiff, reduceIte] at *
  all_goals grind [lang_grind, ObjArmPost, ObjOk, ObjFail, boolEndN]

theorem objLoop_spec (hb : b.size < 2 ^ 63) (hN : NextSpec p b) (bit : Word → Word)
    (val : Word → Word → Word → Word) (mask sm : Word) (disp : Stmt) (hd : DispOK p b bit val sm disp)
    (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.mem.arr8 IN = b⦄
    exec p n (objLoop mask disp)
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [0] = [objN bit val mask sm b (s₀.loc 0) (s₀.loc 1) (s₀.loc 2)]; ⊤⦄ := by
  induction n generalizing s₀ with
  | zero => vcgen [exec] <;> grind
  | succ n ih =>
    rw [exec, step_while (w := objLoop mask disp) rfl]
    vcgen [step, L.evalE_spec, L.evalC_spec, evalArgs, setLoc, setLocs, ih, hd n, hN n]
    all_goals vc_subst
    all_goals subst_vars
    all_goals try rfl
    all_goals simp only [Cond.pval, Expr.pval, St.setLoc_loc, St.setLocs_nil, St.setLocs_cons,
        List.headD_cons, List.tail_cons, Cmp.eval, BinOp.eval, beq_iff_eq, bne_iff_ne, ne_eq,
        Nat.reduceEqDiff, reduceIte] at *
    all_goals grind [lang_grind, ObjArmPost, ObjOk, ObjFail]

theorem dispOf_spec (bit : Word → Word) (val : Word → Word → Word → Word) (sm : Word)
    (l : List (Word × Stmt)) (hl : ArmsOK p b bit val sm l) (n : Nat) (s₁ : St)
    (hz : s₁.loc 5 ∉ l.map Prod.fst → bit (s₁.loc 5) = 0) :
    ⦃fun s => s = s₁ ∧ s.mem.arr8 IN = b ∧ (s.loc 6).toNat ≤ b.size⦄
    step p (exec p n) (dispOf l)
    ⦃fun r s' => ObjArmPost (val (s₁.loc 5) (s₁.loc 4) (s₁.loc 6)) (bit (s₁.loc 5)) sm s₁ r s'; ⊤⦄ := by
  induction l with
  | nil =>
    simp only [dispOf]
    have hz := hz (by simp)
    vcgen [step, L.evalE_spec, evalArgs]
    all_goals grind [lang_grind, ObjArmPost, ObjOk, ObjFail, Expr.pval]
  | cons ka l ih =>
    obtain ⟨k, a⟩ := ka
    obtain ⟨ha, hl⟩ := hl
    by_cases hk : s₁.loc 5 = k
    · subst hk
      simp only [dispOf]
      vcgen [step, L.evalC_spec, ha n]
      all_goals grind [Cond.pval, Expr.pval, Cmp.eval]
    · have ih := ih hl (fun h => hz (by simp_all))
      simp only [dispOf]
      vcgen [step, L.evalC_spec, ih, ha n]
      all_goals grind [Cond.pval, Expr.pval, Cmp.eval]

theorem dispOf_ok (bit : Word → Word) (val : Word → Word → Word → Word) (sm : Word)
    (l : List (Word × Stmt)) (hl : ArmsOK p b bit val sm l) (hz : ∀ k, k ∉ l.map Prod.fst → bit k = 0) :
    DispOK p b bit val sm (dispOf l) :=
  fun n s₁ => dispOf_spec p b bit val sm l hl n s₁ (hz _)

theorem armSlot_ok (hS : SlotSpec p b) (B B' sm : Word) (hB : B' = B ∧ B ≠ 0 ∧ B &&& sm = 0)
    (e : Word → Word → Word)
    (he : ∀ ks v, e ks v = slotNatN b ks v) : ArmOK p b (armSlot B) e B' sm := by
  intro n s₁
  obtain ⟨rfl, hB, hBs⟩ := hB
  rw [show e = fun ks v => slotNatN b ks v from funext fun ks => funext fun v => he ks v]
  exact armSlot_spec p b hS B' sm hB hBs n s₁

theorem armList_ok (hL : ListSpec p b) (B B' sm : Word) (hB : B' = B ∧ B ≠ 0 ∧ B &&& sm = 0)
    (e : Word → Word → Word)
    (he : ∀ ks v, e ks v = (natListEntryN b v).1) : ArmOK p b (armList B) e B' sm := by
  intro n s₁
  obtain ⟨rfl, hB, hBs⟩ := hB
  rw [show e = fun _ v => (natListEntryN b v).1 from funext fun ks => funext fun v => he ks v]
  exact armList_spec p b hL B' sm hB hBs n s₁

theorem armBool_ok (hb : b.size < 2 ^ 63) (hBs : BoolSpec p b) (B B' sm : Word)
    (hB : B' = B ∧ B ≠ 0 ∧ B &&& sm = 0)
    (e : Word → Word → Word) (he : ∀ ks v, e ks v = boolEndN b v) : ArmOK p b (armBool B) e B' sm := by
  intro n s₁
  obtain ⟨rfl, hB, hBm⟩ := hB
  rw [show e = fun _ v => boolEndN b v from funext fun ks => funext fun v => he ks v]
  exact armBool_spec p b hb hBs B' sm hB hBm n s₁

theorem armOne_ok (f : FnName) (fN : Word → Word) (hf : OneSpec p b f fN)
    (B B' sm : Word) (hB : B' = B ∧ B ≠ 0 ∧ B &&& sm = 0) (e : Word → Word → Word)
    (he : ∀ ks v, e ks v = fN v) : ArmOK p b (armOne f B) e B' sm := by
  intro n s₁
  obtain ⟨rfl, hB, hBs⟩ := hB
  rw [show e = fun _ v => fN v from funext fun ks => funext fun v => he ks v]
  exact armOne_spec p b f fN hf B' sm hB hBs n s₁

theorem armStr_ok (f : FnName) (fN : Word → Word) (hf : OneSpec p b f fN)
    (B B' sm : Word) (hB : B' = B ∧ B ≠ 0 ∧ B &&& sm ≠ 0) (e : Word → Word → Word)
    (he : ∀ ks v, e ks v = fN v) : ArmOK p b (armStr f B) e B' sm := by
  intro n s₁
  obtain ⟨rfl, hB, hBs⟩ := hB
  rw [show e = fun _ v => fN v from funext fun ks => funext fun v => he ks v]
  exact armStr_spec p b f fN hf B' sm hB hBs n s₁

end generic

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
    (hphn : p.lookup "hints_num" = some hintsNum)
    (hpho : p.lookup "hints_obj" = some hintsObj)
    (hph : p.lookup "scan_hints" = some scanHints)
    (hpl : p.lookup "scan_nat_list" = some scanNatList)
    (hpml : p.lookup "match_lit" = some L.Scan.Lit.matchLit)
    (hpb : p.lookup "scan_bool" = some L.Scan.Lit.scanBool)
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
    (hp_strName : p.lookup "scan_str_name" = some scanStrName)
    (hp_numName : p.lookup "scan_num_name" = some scanNumName)
    (hp_app : p.lookup "scan_app" = some scanApp)
    (hp_binder : p.lookup "scan_binder" = some scanBinder)
    (hp_letE : p.lookup "scan_let" = some scanLetE)
    (hp_constE : p.lookup "scan_const" = some scanConstE)
    (hp_proj : p.lookup "scan_proj" = some scanProj)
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
    (hes : L.Scan.Values.EscOK p b)
    (hpkm : p.lookup "key_of_member" = some L.Scan.Values.keyOfMember)
    (hpss : p.lookup "spell_slow" = some L.Scan.Values.spellSlow)


attribute [local lang_grind] strNameBit strNameVal Mbr.err

include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hes hpkm in
theorem strNameLoop_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.mem.arr8 IN = b⦄
    exec p n strNameLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [0] = [objN strNameBit (strNameVal b) 3 2 b (s₀.loc 0) (s₀.loc 1) (s₀.loc 2)]; ⊤⦄ := by
  rw [strNameLoop_eq]
  refine objLoop_spec p b hb (nextMember_spec p b hb hpw hpk hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hpsc hes hpkm) _ _ _ _ _ (dispOf_ok p b _ _ _ _ ?_ ?_) n s₀
  · exact ⟨armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [strNameVal]),
      armStr_ok p b _ _ (L.Scan.Str.scanString_spec p b hb ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [strNameVal]),
      trivial⟩
  · intro k hk
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, not_or] at hk
    simp [strNameBit, hk]


include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hp_strName hes hpkm in
@[refines_part ConLeche.Frontend.scanStrName "validity"]
theorem scanStrName_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "scan_str_name" [i]
    ⦃fun r s' => s' = s₀ ∧ r = [strNameN b i]; ⊤⦄ := by
  rw [invoke_eq _ hp_strName]
  simp only [callFn, scanStrName]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, strNameN, objEntryN] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, ld8, fun s₀ => Triple.step_exec (strNameLoop_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hes hpkm (n + 1) s₀)] <;> finish




attribute [local lang_grind] numNameBit numNameVal Mbr.err

include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hes hpkm hpsc in
theorem numNameLoop_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.mem.arr8 IN = b⦄
    exec p n numNameLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [0] = [objN numNameBit (numNameVal b) 3 0 b (s₀.loc 0) (s₀.loc 1) (s₀.loc 2)]; ⊤⦄ := by
  rw [numNameLoop_eq]
  refine objLoop_spec p b hb (nextMember_spec p b hb hpw hpk hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hpsc hes hpkm) _ _ _ _ _ (dispOf_ok p b _ _ _ _ ?_ ?_) n s₀
  · exact ⟨armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [numNameVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [numNameVal]),
      trivial⟩
  · intro k hk
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, not_or] at hk
    simp [numNameBit, hk]


include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hp_numName hes hpkm hpsc in
@[refines_part ConLeche.Frontend.scanNumName "validity"]
theorem scanNumName_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "scan_num_name" [i]
    ⦃fun r s' => s' = s₀ ∧ r = [numNameN b i]; ⊤⦄ := by
  rw [invoke_eq _ hp_numName]
  simp only [callFn, scanNumName]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, numNameN, objEntryN] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, ld8, fun s₀ => Triple.step_exec (numNameLoop_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpsc hes hpkm (n + 1) s₀)] <;> finish




attribute [local lang_grind] appBit appVal Mbr.err

include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hes hpkm hpsc in
theorem appLoop_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.mem.arr8 IN = b⦄
    exec p n appLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [0] = [objN appBit (appVal b) 3 0 b (s₀.loc 0) (s₀.loc 1) (s₀.loc 2)]; ⊤⦄ := by
  rw [appLoop_eq]
  refine objLoop_spec p b hb (nextMember_spec p b hb hpw hpk hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hpsc hes hpkm) _ _ _ _ _ (dispOf_ok p b _ _ _ _ ?_ ?_) n s₀
  · exact ⟨armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [appVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [appVal]),
      trivial⟩
  · intro k hk
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, not_or] at hk
    simp [appBit, hk]


include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hp_app hes hpkm hpsc in
@[refines_part ConLeche.Frontend.scanAppExpr "validity"]
theorem scanApp_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "scan_app" [i]
    ⦃fun r s' => s' = s₀ ∧ r = [appN b i]; ⊤⦄ := by
  rw [invoke_eq _ hp_app]
  simp only [callFn, scanApp]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, appN, objEntryN] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, ld8, fun s₀ => Triple.step_exec (appLoop_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpsc hes hpkm (n + 1) s₀)] <;> finish




attribute [local lang_grind] binderBit binderVal Mbr.err

include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpmw hpi hes hpkm hpss hpsc in
theorem binderLoop_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.mem.arr8 IN = b⦄
    exec p n binderLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [0] = [objN binderBit (binderVal b) 15 1 b (s₀.loc 0) (s₀.loc 1) (s₀.loc 2)]; ⊤⦄ := by
  rw [binderLoop_eq]
  refine objLoop_spec p b hb (nextMember_spec p b hb hpw hpk hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hpsc hes hpkm) _ _ _ _ _ (dispOf_ok p b _ _ _ _ ?_ ?_) n s₀
  · exact ⟨armStr_ok p b _ _ (scanBinderInfo_spec p b hb ‹_› ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [binderVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [binderVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [binderVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [binderVal]),
      trivial⟩
  · intro k hk
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, not_or] at hk
    simp [binderBit, hk]


include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpmw hpi hp_binder hes hpkm hpss hpsc in
@[refines_part ConLeche.Frontend.scanLamExpr "validity", refines_part ConLeche.Frontend.scanForallExpr "validity"]
theorem scanBinder_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "scan_binder" [i]
    ⦃fun r s' => s' = s₀ ∧ r = [binderN b i]; ⊤⦄ := by
  rw [invoke_eq _ hp_binder]
  simp only [callFn, scanBinder]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, binderN, objEntryN] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, ld8, fun s₀ => Triple.step_exec (binderLoop_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpmw hpi hpsc hes hpkm hpss (n + 1) s₀)] <;> finish




attribute [local lang_grind] letEBit letEVal Mbr.err

include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpml hpb hes hpkm hpsc in
theorem letELoop_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.mem.arr8 IN = b⦄
    exec p n letELoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [0] = [objN letEBit (letEVal b) 27 0 b (s₀.loc 0) (s₀.loc 1) (s₀.loc 2)]; ⊤⦄ := by
  have hb64 : b.size < 2 ^ 64 := by omega
  rw [letELoop_eq]
  refine objLoop_spec p b hb (nextMember_spec p b hb hpw hpk hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hpsc hes hpkm) _ _ _ _ _ (dispOf_ok p b _ _ _ _ ?_ ?_) n s₀
  · exact ⟨armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [letEVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [letEVal]),
      armBool_ok p b hb (L.Scan.Lit.scanBool_spec p ‹_› ‹_› b hb64) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [letEVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [letEVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [letEVal]),
      trivial⟩
  · intro k hk
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, not_or] at hk
    simp [letEBit, hk]


include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpml hpb hp_letE hes hpkm hpsc in
@[refines_part ConLeche.Frontend.scanLetExpr "validity"]
theorem scanLetE_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "scan_let" [i]
    ⦃fun r s' => s' = s₀ ∧ r = [letEN b i]; ⊤⦄ := by
  rw [invoke_eq _ hp_letE]
  simp only [callFn, scanLetE]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, letEN, objEntryN] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, ld8, fun s₀ => Triple.step_exec (letELoop_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpml hpb hpsc hes hpkm (n + 1) s₀)] <;> finish




attribute [local lang_grind] constEBit constEVal Mbr.err

include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hes hpkm hpsc in
theorem constELoop_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.mem.arr8 IN = b⦄
    exec p n constELoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [0] = [objN constEBit (constEVal b) 3 0 b (s₀.loc 0) (s₀.loc 1) (s₀.loc 2)]; ⊤⦄ := by
  rw [constELoop_eq]
  refine objLoop_spec p b hb (nextMember_spec p b hb hpw hpk hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hpsc hes hpkm) _ _ _ _ _ (dispOf_ok p b _ _ _ _ ?_ ?_) n s₀
  · exact ⟨armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [constEVal]),
      armList_ok p b (scanNatList_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [constEVal]),
      trivial⟩
  · intro k hk
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, not_or] at hk
    simp [constEBit, hk]


include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hp_constE hes hpkm hpsc in
@[refines_part ConLeche.Frontend.scanConstExpr "validity"]
theorem scanConstE_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "scan_const" [i]
    ⦃fun r s' => s' = s₀ ∧ r = [constEN b i]; ⊤⦄ := by
  rw [invoke_eq _ hp_constE]
  simp only [callFn, scanConstE]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, constEN, objEntryN] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, ld8, fun s₀ => Triple.step_exec (constELoop_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpsc hes hpkm (n + 1) s₀)] <;> finish




attribute [local lang_grind] projBit projVal Mbr.err

include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hes hpkm hpsc in
theorem projLoop_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.mem.arr8 IN = b⦄
    exec p n projLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [0] = [objN projBit (projVal b) 7 0 b (s₀.loc 0) (s₀.loc 1) (s₀.loc 2)]; ⊤⦄ := by
  rw [projLoop_eq]
  refine objLoop_spec p b hb (nextMember_spec p b hb hpw hpk hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hpsc hes hpkm) _ _ _ _ _ (dispOf_ok p b _ _ _ _ ?_ ?_) n s₀
  · exact ⟨armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [projVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [projVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [projVal]),
      trivial⟩
  · intro k hk
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, not_or] at hk
    simp [projBit, hk]


include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hp_proj hes hpkm hpsc in
@[refines_part ConLeche.Frontend.scanProjExpr "validity"]
theorem scanProj_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "scan_proj" [i]
    ⦃fun r s' => s' = s₀ ∧ r = [projN b i]; ⊤⦄ := by
  rw [invoke_eq _ hp_proj]
  simp only [callFn, scanProj]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, projN, objEntryN] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, ld8, fun s₀ => Triple.step_exec (projLoop_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpsc hes hpkm (n + 1) s₀)] <;> finish




attribute [local lang_grind] ruleBit ruleVal Mbr.err

include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hes hpkm hpsc in
theorem ruleLoop_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.mem.arr8 IN = b⦄
    exec p n ruleLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [0] = [objN ruleBit (ruleVal b) 7 0 b (s₀.loc 0) (s₀.loc 1) (s₀.loc 2)]; ⊤⦄ := by
  rw [ruleLoop_eq]
  refine objLoop_spec p b hb (nextMember_spec p b hb hpw hpk hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hpsc hes hpkm) _ _ _ _ _ (dispOf_ok p b _ _ _ _ ?_ ?_) n s₀
  · exact ⟨armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [ruleVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [ruleVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [ruleVal]),
      trivial⟩
  · intro k hk
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, not_or] at hk
    simp [ruleBit, hk]


include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hp_rule hes hpkm hpsc in
@[refines_part ConLeche.Frontend.scanRule "validity"]
theorem scanRule_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "scan_rule" [i]
    ⦃fun r s' => s' = s₀ ∧ r = [ruleN b i]; ⊤⦄ := by
  rw [invoke_eq _ hp_rule]
  simp only [callFn, scanRule]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, ruleN, objEntryN] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, ld8, fun s₀ => Triple.step_exec (ruleLoop_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpsc hes hpkm (n + 1) s₀)] <;> finish




attribute [local lang_grind] Mbr.err

include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hp_rule hes hpkm hpsc in
theorem rulesLoop_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.mem.arr8 IN = b⦄
    exec p n rulesLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [0] = [objListN (ruleN b) b (s₀.loc 0) (s₀.loc 1) (s₀.loc 2)]; ⊤⦄ := by
  induction n generalizing s₀ with
  | zero => vcgen [exec] <;> grind
  | succ n ih =>
    rw [exec, step_while (w := rulesLoop) rfl]
    sym (gen := 16) only [lang_grind] =>
      vcgen [step, evalE, evalC, evalArgs, setLoc, setLocs, ld8, ih,
        scanRule_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpsc hp_rule hes hpkm n] <;> finish [St.setLoc]


include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hp_rule hp_rules hes hpkm hpsc in
@[refines_part ConLeche.Frontend.scanRules "validity"]
theorem scanRules_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "scan_rules" [i]
    ⦃fun r s' => s' = s₀ ∧ r = [rulesN b i]; ⊤⦄ := by
  rw [invoke_eq _ hp_rules]
  simp only [callFn, scanRules]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, rulesN, objListEntryN] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, ld8, fun s₀ => Triple.step_exec (rulesLoop_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpsc hp_rule hes hpkm (n + 1) s₀)] <;> finish




attribute [local lang_grind] indRecBit indRecVal Mbr.err

include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hp_rule hp_rules hes hpkm hpsc in
theorem indRecLoop_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.mem.arr8 IN = b⦄
    exec p n indRecLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [0] = [objN indRecBit (indRecVal b) 2047 0 b (s₀.loc 0) (s₀.loc 1) (s₀.loc 2)]; ⊤⦄ := by
  have hb64 : b.size < 2 ^ 64 := by omega
  rw [indRecLoop_eq]
  refine objLoop_spec p b hb (nextMember_spec p b hb hpw hpk hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hpsc hes hpkm) _ _ _ _ _ (dispOf_ok p b _ _ _ _ ?_ ?_) n s₀
  · exact ⟨armList_ok p b (scanNatList_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indRecVal]),
      armBool_ok p b hb (L.Scan.Lit.scanBool_spec p ‹_› ‹_› b hb64) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indRecVal]),
      armBool_ok p b hb (L.Scan.Lit.scanBool_spec p ‹_› ‹_› b hb64) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indRecVal]),
      armList_ok p b (scanNatList_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indRecVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indRecVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indRecVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indRecVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indRecVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indRecVal]),
      armOne_ok p b _ _ (scanRules_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpsc hp_rule hp_rules hes hpkm) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indRecVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indRecVal]),
      trivial⟩
  · intro k hk
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, not_or] at hk
    simp [indRecBit, hk]


include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hp_rule hp_rules hp_indRec hes hpkm hpsc in
@[refines_part ConLeche.Frontend.scanIndRec "validity"]
theorem scanIndRec_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "scan_ind_rec" [i]
    ⦃fun r s' => s' = s₀ ∧ r = [indRecN b i]; ⊤⦄ := by
  rw [invoke_eq _ hp_indRec]
  simp only [callFn, scanIndRec]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, indRecN, objEntryN] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, ld8, fun s₀ => Triple.step_exec (indRecLoop_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hpsc hp_rule hp_rules hes hpkm (n + 1) s₀)] <;> finish




attribute [local lang_grind] Mbr.err

include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hp_rule hp_rules hp_indRec hes hpkm hpsc in
theorem indRecsLoop_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.mem.arr8 IN = b⦄
    exec p n indRecsLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [0] = [objListN (indRecN b) b (s₀.loc 0) (s₀.loc 1) (s₀.loc 2)]; ⊤⦄ := by
  induction n generalizing s₀ with
  | zero => vcgen [exec] <;> grind
  | succ n ih =>
    rw [exec, step_while (w := indRecsLoop) rfl]
    sym (gen := 16) only [lang_grind] =>
      vcgen [step, evalE, evalC, evalArgs, setLoc, setLocs, ld8, ih,
        scanIndRec_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hpsc hp_rule hp_rules hp_indRec hes hpkm n] <;> finish [St.setLoc]


include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hp_rule hp_rules hp_indRec hp_indRecs hes hpkm hpsc in
@[refines_part ConLeche.Frontend.scanIndRecs "validity"]
theorem scanIndRecs_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "scan_ind_recs" [i]
    ⦃fun r s' => s' = s₀ ∧ r = [indRecsN b i]; ⊤⦄ := by
  rw [invoke_eq _ hp_indRecs]
  simp only [callFn, scanIndRecs]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, indRecsN, objListEntryN] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, ld8, fun s₀ => Triple.step_exec (indRecsLoop_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hpsc hp_rule hp_rules hp_indRec hes hpkm (n + 1) s₀)] <;> finish




attribute [local lang_grind] indTypeBit indTypeVal Mbr.err

include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hes hpkm hpsc in
theorem indTypeLoop_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.mem.arr8 IN = b⦄
    exec p n indTypeLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [0] = [objN indTypeBit (indTypeVal b) 2039 0 b (s₀.loc 0) (s₀.loc 1) (s₀.loc 2)]; ⊤⦄ := by
  have hb64 : b.size < 2 ^ 64 := by omega
  rw [indTypeLoop_eq]
  refine objLoop_spec p b hb (nextMember_spec p b hb hpw hpk hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hpsc hes hpkm) _ _ _ _ _ (dispOf_ok p b _ _ _ _ ?_ ?_) n s₀
  · exact ⟨armList_ok p b (scanNatList_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indTypeVal]),
      armList_ok p b (scanNatList_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indTypeVal]),
      armBool_ok p b hb (L.Scan.Lit.scanBool_spec p ‹_› ‹_› b hb64) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indTypeVal]),
      armBool_ok p b hb (L.Scan.Lit.scanBool_spec p ‹_› ‹_› b hb64) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indTypeVal]),
      armBool_ok p b hb (L.Scan.Lit.scanBool_spec p ‹_› ‹_› b hb64) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indTypeVal]),
      armBool_ok p b hb (L.Scan.Lit.scanBool_spec p ‹_› ‹_› b hb64) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indTypeVal]),
      armBool_ok p b hb (L.Scan.Lit.scanBool_spec p ‹_› ‹_› b hb64) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indTypeVal]),
      armBool_ok p b hb (L.Scan.Lit.scanBool_spec p ‹_› ‹_› b hb64) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indTypeVal]),
      armBool_ok p b hb (L.Scan.Lit.scanBool_spec p ‹_› ‹_› b hb64) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indTypeVal]),
      armBool_ok p b hb (L.Scan.Lit.scanBool_spec p ‹_› ‹_› b hb64) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indTypeVal]),
      armList_ok p b (scanNatList_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indTypeVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indTypeVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indTypeVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indTypeVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indTypeVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indTypeVal]),
      trivial⟩
  · intro k hk
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, not_or] at hk
    simp [indTypeBit, hk]


include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hp_indType hes hpkm hpsc in
@[refines_part ConLeche.Frontend.scanIndType "validity"]
theorem scanIndType_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "scan_ind_type" [i]
    ⦃fun r s' => s' = s₀ ∧ r = [indTypeN b i]; ⊤⦄ := by
  rw [invoke_eq _ hp_indType]
  simp only [callFn, scanIndType]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, indTypeN, objEntryN] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, ld8, fun s₀ => Triple.step_exec (indTypeLoop_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hpsc hes hpkm (n + 1) s₀)] <;> finish




attribute [local lang_grind] Mbr.err

include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hp_indType hes hpkm hpsc in
theorem indTypesLoop_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.mem.arr8 IN = b⦄
    exec p n indTypesLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [0] = [objListN (indTypeN b) b (s₀.loc 0) (s₀.loc 1) (s₀.loc 2)]; ⊤⦄ := by
  induction n generalizing s₀ with
  | zero => vcgen [exec] <;> grind
  | succ n ih =>
    rw [exec, step_while (w := indTypesLoop) rfl]
    sym (gen := 16) only [lang_grind] =>
      vcgen [step, evalE, evalC, evalArgs, setLoc, setLocs, ld8, ih,
        scanIndType_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hpsc hp_indType hes hpkm n] <;> finish [St.setLoc]


include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hp_indType hp_indTypes hes hpkm hpsc in
@[refines_part ConLeche.Frontend.scanIndTypes "validity"]
theorem scanIndTypes_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "scan_ind_types" [i]
    ⦃fun r s' => s' = s₀ ∧ r = [indTypesN b i]; ⊤⦄ := by
  rw [invoke_eq _ hp_indTypes]
  simp only [callFn, scanIndTypes]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, indTypesN, objListEntryN] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, ld8, fun s₀ => Triple.step_exec (indTypesLoop_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hpsc hp_indType hes hpkm (n + 1) s₀)] <;> finish




attribute [local lang_grind] indCtorBit indCtorVal Mbr.err

include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hes hpkm hpsc in
theorem indCtorLoop_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.mem.arr8 IN = b⦄
    exec p n indCtorLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [0] = [objN indCtorBit (indCtorVal b) 252 0 b (s₀.loc 0) (s₀.loc 1) (s₀.loc 2)]; ⊤⦄ := by
  have hb64 : b.size < 2 ^ 64 := by omega
  rw [indCtorLoop_eq]
  refine objLoop_spec p b hb (nextMember_spec p b hb hpw hpk hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hpsc hes hpkm) _ _ _ _ _ (dispOf_ok p b _ _ _ _ ?_ ?_) n s₀
  · exact ⟨armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indCtorVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indCtorVal]),
      armBool_ok p b hb (L.Scan.Lit.scanBool_spec p ‹_› ‹_› b hb64) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indCtorVal]),
      armList_ok p b (scanNatList_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indCtorVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indCtorVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indCtorVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indCtorVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indCtorVal]),
      trivial⟩
  · intro k hk
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, not_or] at hk
    simp [indCtorBit, hk]


include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hp_indCtor hes hpkm hpsc in
@[refines_part ConLeche.Frontend.scanIndCtor "validity"]
theorem scanIndCtor_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "scan_ind_ctor" [i]
    ⦃fun r s' => s' = s₀ ∧ r = [indCtorN b i]; ⊤⦄ := by
  rw [invoke_eq _ hp_indCtor]
  simp only [callFn, scanIndCtor]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, indCtorN, objEntryN] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, ld8, fun s₀ => Triple.step_exec (indCtorLoop_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hpsc hes hpkm (n + 1) s₀)] <;> finish




attribute [local lang_grind] Mbr.err

include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hp_indCtor hes hpkm hpsc in
theorem indCtorsLoop_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.mem.arr8 IN = b⦄
    exec p n indCtorsLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [0] = [objListN (indCtorN b) b (s₀.loc 0) (s₀.loc 1) (s₀.loc 2)]; ⊤⦄ := by
  induction n generalizing s₀ with
  | zero => vcgen [exec] <;> grind
  | succ n ih =>
    rw [exec, step_while (w := indCtorsLoop) rfl]
    sym (gen := 16) only [lang_grind] =>
      vcgen [step, evalE, evalC, evalArgs, setLoc, setLocs, ld8, ih,
        scanIndCtor_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hpsc hp_indCtor hes hpkm n] <;> finish [St.setLoc]


include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hp_indCtor hp_indCtors hes hpkm hpsc in
@[refines_part ConLeche.Frontend.scanIndCtors "validity"]
theorem scanIndCtors_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "scan_ind_ctors" [i]
    ⦃fun r s' => s' = s₀ ∧ r = [indCtorsN b i]; ⊤⦄ := by
  rw [invoke_eq _ hp_indCtors]
  simp only [callFn, scanIndCtors]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, indCtorsN, objListEntryN] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, ld8, fun s₀ => Triple.step_exec (indCtorsLoop_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hpsc hp_indCtor hes hpkm (n + 1) s₀)] <;> finish




attribute [local lang_grind] axiomDBit axiomDVal Mbr.err

include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hes hpkm hpsc in
theorem axiomDLoop_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.mem.arr8 IN = b⦄
    exec p n axiomDLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [0] = [objN axiomDBit (axiomDVal b) 15 0 b (s₀.loc 0) (s₀.loc 1) (s₀.loc 2)]; ⊤⦄ := by
  have hb64 : b.size < 2 ^ 64 := by omega
  rw [axiomDLoop_eq]
  refine objLoop_spec p b hb (nextMember_spec p b hb hpw hpk hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hpsc hes hpkm) _ _ _ _ _ (dispOf_ok p b _ _ _ _ ?_ ?_) n s₀
  · exact ⟨armBool_ok p b hb (L.Scan.Lit.scanBool_spec p ‹_› ‹_› b hb64) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [axiomDVal]),
      armList_ok p b (scanNatList_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [axiomDVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [axiomDVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [axiomDVal]),
      trivial⟩
  · intro k hk
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, not_or] at hk
    simp [axiomDBit, hk]


include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hp_axiomD hes hpkm hpsc in
@[refines_part ConLeche.Frontend.scanAxiomDecl "validity"]
theorem scanAxiomD_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "scan_axiom" [i]
    ⦃fun r s' => s' = s₀ ∧ r = [axiomDN b i]; ⊤⦄ := by
  rw [invoke_eq _ hp_axiomD]
  simp only [callFn, scanAxiomD]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, axiomDN, objEntryN] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, ld8, fun s₀ => Triple.step_exec (axiomDLoop_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hpsc hes hpkm (n + 1) s₀)] <;> finish




attribute [local lang_grind] defDBit defDVal Mbr.err

include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpmw hphn hpho hph hpl hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hes hpkm hpss in
theorem defDLoop_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.mem.arr8 IN = b⦄
    exec p n defDLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [0] = [objN defDBit (defDVal b) 124 18 b (s₀.loc 0) (s₀.loc 1) (s₀.loc 2)]; ⊤⦄ := by
  rw [defDLoop_eq]
  refine objLoop_spec p b hb (nextMember_spec p b hb hpw hpk hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hpsc hes hpkm) _ _ _ _ _ (dispOf_ok p b _ _ _ _ ?_ ?_) n s₀
  · exact ⟨armList_ok p b (scanNatList_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [defDVal]),
      armStr_ok p b _ _ (scanHints_spec p b hb ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [defDVal]),
      armList_ok p b (scanNatList_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [defDVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [defDVal]),
      armStr_ok p b _ _ (L.Scan.Str.scanString_spec p b hb ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [defDVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [defDVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [defDVal]),
      trivial⟩
  · intro k hk
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, not_or] at hk
    simp [defDBit, hk]


include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpmw hphn hpho hph hpl hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hp_defD hes hpkm hpss in
@[refines_part ConLeche.Frontend.scanDefDecl "validity"]
theorem scanDefD_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "scan_def" [i]
    ⦃fun r s' => s' = s₀ ∧ r = [defDN b i]; ⊤⦄ := by
  rw [invoke_eq _ hp_defD]
  simp only [callFn, scanDefD]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, defDN, objEntryN] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, ld8, fun s₀ => Triple.step_exec (defDLoop_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpmw hphn hpho hph hpl hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hes hpkm hpss (n + 1) s₀)] <;> finish




attribute [local lang_grind] thmDBit thmDVal Mbr.err

include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hes hpkm hpsc in
theorem thmDLoop_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.mem.arr8 IN = b⦄
    exec p n thmDLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [0] = [objN thmDBit (thmDVal b) 30 0 b (s₀.loc 0) (s₀.loc 1) (s₀.loc 2)]; ⊤⦄ := by
  rw [thmDLoop_eq]
  refine objLoop_spec p b hb (nextMember_spec p b hb hpw hpk hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hpsc hes hpkm) _ _ _ _ _ (dispOf_ok p b _ _ _ _ ?_ ?_) n s₀
  · exact ⟨armList_ok p b (scanNatList_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [thmDVal]),
      armList_ok p b (scanNatList_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [thmDVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [thmDVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [thmDVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [thmDVal]),
      trivial⟩
  · intro k hk
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, not_or] at hk
    simp [thmDBit, hk]


include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hp_thmD hes hpkm hpsc in
@[refines_part ConLeche.Frontend.scanThmDecl "validity"]
theorem scanThmD_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "scan_thm" [i]
    ⦃fun r s' => s' = s₀ ∧ r = [thmDN b i]; ⊤⦄ := by
  rw [invoke_eq _ hp_thmD]
  simp only [callFn, scanThmD]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, thmDN, objEntryN] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, ld8, fun s₀ => Triple.step_exec (thmDLoop_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpsc hes hpkm (n + 1) s₀)] <;> finish




attribute [local lang_grind] opaqueDBit opaqueDVal Mbr.err

include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hes hpkm hpsc in
theorem opaqueDLoop_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.mem.arr8 IN = b⦄
    exec p n opaqueDLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [0] = [objN opaqueDBit (opaqueDVal b) 62 0 b (s₀.loc 0) (s₀.loc 1) (s₀.loc 2)]; ⊤⦄ := by
  have hb64 : b.size < 2 ^ 64 := by omega
  rw [opaqueDLoop_eq]
  refine objLoop_spec p b hb (nextMember_spec p b hb hpw hpk hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hpsc hes hpkm) _ _ _ _ _ (dispOf_ok p b _ _ _ _ ?_ ?_) n s₀
  · exact ⟨armList_ok p b (scanNatList_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [opaqueDVal]),
      armBool_ok p b hb (L.Scan.Lit.scanBool_spec p ‹_› ‹_› b hb64) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [opaqueDVal]),
      armList_ok p b (scanNatList_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [opaqueDVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [opaqueDVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [opaqueDVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [opaqueDVal]),
      trivial⟩
  · intro k hk
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, not_or] at hk
    simp [opaqueDBit, hk]


include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hp_opaqueD hes hpkm hpsc in
@[refines_part ConLeche.Frontend.scanOpaqueDecl "validity"]
theorem scanOpaqueD_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "scan_opaque" [i]
    ⦃fun r s' => s' = s₀ ∧ r = [opaqueDN b i]; ⊤⦄ := by
  rw [invoke_eq _ hp_opaqueD]
  simp only [callFn, scanOpaqueD]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, opaqueDN, objEntryN] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, ld8, fun s₀ => Triple.step_exec (opaqueDLoop_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hpsc hes hpkm (n + 1) s₀)] <;> finish




attribute [local lang_grind] quotDBit quotDVal Mbr.err

include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hes hpkm in
theorem quotDLoop_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.mem.arr8 IN = b⦄
    exec p n quotDLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [0] = [objN quotDBit (quotDVal b) 15 1 b (s₀.loc 0) (s₀.loc 1) (s₀.loc 2)]; ⊤⦄ := by
  rw [quotDLoop_eq]
  refine objLoop_spec p b hb (nextMember_spec p b hb hpw hpk hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hpsc hes hpkm) _ _ _ _ _ (dispOf_ok p b _ _ _ _ ?_ ?_) n s₀
  · exact ⟨armStr_ok p b _ _ (L.Scan.Str.scanString_spec p b hb ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [quotDVal]),
      armList_ok p b (scanNatList_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [quotDVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [quotDVal]),
      armSlot_ok p b (slotNat_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [quotDVal]),
      trivial⟩
  · intro k hk
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, not_or] at hk
    simp [quotDBit, hk]


include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hp_quotD hes hpkm in
@[refines_part ConLeche.Frontend.scanQuotDecl "validity"]
theorem scanQuotD_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "scan_quot" [i]
    ⦃fun r s' => s' = s₀ ∧ r = [quotDN b i]; ⊤⦄ := by
  rw [invoke_eq _ hp_quotD]
  simp only [callFn, scanQuotD]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, quotDN, objEntryN] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, ld8, fun s₀ => Triple.step_exec (quotDLoop_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpc hpu8 hpbi hphv hp4 hpux hpue hpsc hpe hpt hes hpkm (n + 1) s₀)] <;> finish




attribute [local lang_grind] indDBit indDVal Mbr.err

include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hp_rule hp_rules hp_indRec hp_indRecs hp_indType hp_indTypes hp_indCtor hp_indCtors hes hpkm hpsc in
theorem indDLoop_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.mem.arr8 IN = b⦄
    exec p n indDLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [0] = [objN indDBit (indDVal b) 26 0 b (s₀.loc 0) (s₀.loc 1) (s₀.loc 2)]; ⊤⦄ := by
  have hb64 : b.size < 2 ^ 64 := by omega
  rw [indDLoop_eq]
  refine objLoop_spec p b hb (nextMember_spec p b hb hpw hpk hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hpsc hes hpkm) _ _ _ _ _ (dispOf_ok p b _ _ _ _ ?_ ?_) n s₀
  · exact ⟨armList_ok p b (scanNatList_spec p b hb ‹_› ‹_› ‹_›) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indDVal]),
      armOne_ok p b _ _ (scanIndCtors_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hpsc hp_indCtor hp_indCtors hes hpkm) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indDVal]),
      armBool_ok p b hb (L.Scan.Lit.scanBool_spec p ‹_› ‹_› b hb64) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indDVal]),
      armOne_ok p b _ _ (scanIndRecs_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hpsc hp_rule hp_rules hp_indRec hp_indRecs hes hpkm) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indDVal]),
      armOne_ok p b _ _ (scanIndTypes_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hpsc hp_indType hp_indTypes hes hpkm) _ _ _ ⟨by decide, by decide, by decide⟩ _ (fun _ _ => by simp [indDVal]),
      trivial⟩
  · intro k hk
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, not_or] at hk
    simp [indDBit, hk]


include hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hp_rule hp_rules hp_indRec hp_indRecs hp_indType hp_indTypes hp_indCtor hp_indCtors hp_indD hes hpkm hpsc in
@[refines_part ConLeche.Frontend.scanIndDecl "validity"]
theorem scanIndD_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "scan_ind_decl" [i]
    ⦃fun r s' => s' = s₀ ∧ r = [indDN b i]; ⊤⦄ := by
  rw [invoke_eq _ hp_indD]
  simp only [callFn, scanIndD]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, indDN, objEntryN] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, ld8, fun s₀ => Triple.step_exec (indDLoop_spec p b hb hpw hpd hpk hpn hpa1 hpa2 hpa3 hpa4 hpa5 hpa6 hpa hpv hpm hps hpl hpml hpb hpsc hp_rule hp_rules hp_indRec hp_indRecs hp_indType hp_indTypes hp_indCtor hp_indCtors hes hpkm (n + 1) s₀)] <;> finish


end specs

end L.Scan.Records
