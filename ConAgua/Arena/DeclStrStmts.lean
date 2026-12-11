module

public import ConAgua.Arena.DeclByteBase
public import ConAgua.Arena.DeclDivModSpec.EqAt1
public import ConAgua.Arena.DeclArmsStr
import ConAgua.Arena.DeclByteEqs
import ConAgua.Arena.DeclDivModSpec.BoolCtorTyped
import ConAgua.Arena.DeclDivModSpec.Cons
import ConAgua.Arena.IndCopy2
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import ConAgua.Census.Attr
import all ConAgua.Arena.DeclArmsStr

@[expose] public section

/-!
# The UTF-8 certificates' statements under `StageR` (lane `ronsync17`, helper `ronsync17-str2`)

The builders of `DeclArmsStr.lean` ("The statements' pieces", "The UTF-8 certificates"), each a
`CallRef` of its twin (con-ron's `DeclCheck.lean`, task #657) at the stage relation, in the pattern
of `natVar_ref`/`eqAt1_ref` (`DeclDivModSpec/EqAt1.lean`): the straight-line builders by
`Sim.ntB` chains over their callees' refinements; the `IW` layouts by relations:

* `utf8_range_hyps` and `utf8_range_bytes` write the twin's `List (List EIdx)` flat (`FlatAt`):
  the concatenation of the lists, at the record their call returns;
* `utf8_ranges` returns the slice of five range records `[ho, hl, bo, bl]` (`RangesL`);
* `str_cert_stmts` returns the slice of 4-word statement records `[vars, ho, hl, concl]`
  (`Stmt4L`), `str_cert_steps` writing the range statements into the slice its caller allocated
  (above the caller's top, `wrIW_above`).
-/

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena

/-- The lookups of the statements' builders. -/
structure StrStmtsProg (p : Prog) : Prop extends DmProg2 p, ByteBaseProg p where
  lBleTrue : p.lookup "ble_true" = some bleTrueL
  lLitK : p.lookup "lit_k" = some litKL
  lUtf8Geq : p.lookup "utf8_geq" = some utf8GeqL
  lUtf8Leq : p.lookup "utf8_leq" = some utf8LeqL
  lUtf8U : p.lookup "utf8_u" = some utf8UL
  lUtf8Byte : p.lookup "utf8_byte" = some utf8ByteL
  lUtf8RangeHyps : p.lookup "utf8_range_hyps" = some utf8RangeHypsL
  lUtf8RangeBytes : p.lookup "utf8_range_bytes" = some utf8RangeBytesL
  lRangeRec : p.lookup "range_rec" = some rangeRec
  lUtf8Ranges : p.lookup "utf8_ranges" = some utf8RangesL
  lBytesOnto : p.lookup "bytes_onto" = some bytesOntoL
  lUtf8Valid : p.lookup "cert_utf8_valid" = some utf8ValidL
  lListU8Ty : p.lookup "list_u8_ty" = some listU8TyL
  lStmt4 : p.lookup "stmt4" = some stmt4
  lStrCertSteps : p.lookup "str_cert_steps" = some strCertStepsL
  lStrCertStmts : p.lookup "str_cert_stmts" = some strCertStmtsL
  lStrCertApplied : p.lookup "str_cert_applied" = some strCertAppliedL

section pieces
variable {vis : Word} {fe : IFEnv} {p : Prog}

/-! ## The statements' pieces -/

/-- **The model of `ble_true(a, b)`** (generated). -/
l_model bleTrue_specW (p : Prog) (hp : p.lookup "ble_true" = some bleTrueL)
  fns [hp ↦ bleTrueW list]
  specs [callW_spec p n "pin_at", callW_spec p n "nat_ap2", callW_spec p n "const_e",
    callW_spec p n "eq_at1"]
  grind [arena_grind] bind ntBW

/-- **`ble_true(a, b)` refines `bleTrue`**: `Nat.ble a b = true` at `Bool`. -/
@[refines ConRon.Arena.bleTrue]
theorem bleTrue_ref (hX : StrStmtsProg p) (a b : Word) :
    CallRef p "ble_true" [a, b] (fun m s => StageR vis fe m s ∧ H a ∧ H b)
      (bleTrue (decE a) (decE b)) (KeepPost vis fe decW0E) := by
  refine CallRef.of_sim (M := fun k mm => bleTrueW p (k + 1) mm a b)
    (fun k s₀ => bleTrue_specW p hX.lBleTrue (k + 1) s₀ a b) fun k m s ⟨hS, ha, hb⟩ => ?_
  rw [bleTrueW.arm1]; unfold bleTrue
  have hM := hX.toMasterProg
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 20 natBleName rfl).simG hS (.refl m))
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((natAp2_ref hX.toNatEqProg (r1.headD 0) a b).simG ⟨hS1, hl1, ha, hb⟩ hg1)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 29 boolName rfl).simG hS2 hg2)
    fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  refine Sim.ntB ((constE_ref hM (r3.headD 0)).simG ⟨hS3, hl3⟩ hg3)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 30 boolTrueName rfl).simG hS4 hg4)
    fun r5 _ m5 a5 ⟨hS5, hg5, hl5, rfl⟩ => ?_
  refine Sim.ntB ((constE_ref hM (r5.headD 0)).simG ⟨hS5, hl5⟩ hg5)
    fun r6 _ m6 a6 ⟨hS6, hg6, hl6, rfl⟩ => ?_
  exact Sim.ntRet ((eqAt1_ref hX.toDmProg2 (r4.headD 0) (r2.headD 0) (r6.headD 0)).simG hS6 hg6)
    fun _ _ _ _ _ h => h

/-- **The model of `lit_k(k)`** (generated). -/
l_model litK_specW (p : Prog) (hp : p.lookup "lit_k" = some litKL)
  fns [hp ↦ litKW list]
  specs [callW_spec p n "rom_lit"]
  grind [arena_grind] bind ntBW

/-- **`lit_k(k)` refines `litK`**: `rom_lit` (`romLit_ref`). -/
@[refines ConRon.Arena.litK]
theorem litK_ref (hX : StrStmtsProg p) (k : Word) :
    CallRef p "lit_k" [k] (StageR vis fe) (litK k.toNat) (KeepPost vis fe decW0E) := by
  refine CallRef.of_sim (M := fun j mm => litKW p (j + 1) mm k)
    (fun j s₀ => litK_specW p hX.lLitK (j + 1) s₀ k) fun j m s hS => ?_
  rw [litKW.arm1]; unfold litK
  exact Sim.ntRet ((romLit_ref hX.toByteBaseProg k).simG hS (.refl m)) fun _ _ _ _ _ h => h

/-- **The model of `utf8_geq(n, k)`** (generated). -/
l_model utf8Geq_specW (p : Prog) (hp : p.lookup "utf8_geq" = some utf8GeqL)
  fns [hp ↦ utf8GeqW list]
  specs [callW_spec p n "lit_k", callW_spec p n "ble_true"]
  grind [arena_grind] bind ntBW

/-- **`utf8_geq(n, k)` refines `utf8Geq`**. -/
@[refines ConRon.Arena.utf8Geq]
theorem utf8Geq_ref (hX : StrStmtsProg p) (n k : Word) :
    CallRef p "utf8_geq" [n, k] (fun m s => StageR vis fe m s ∧ H n) (utf8Geq (decE n) k.toNat)
      (KeepPost vis fe decW0E) := by
  refine CallRef.of_sim (M := fun j mm => utf8GeqW p (j + 1) mm n k)
    (fun j s₀ => utf8Geq_specW p hX.lUtf8Geq (j + 1) s₀ n k) fun j m s ⟨hS, hn⟩ => ?_
  rw [utf8GeqW.arm1]; unfold utf8Geq
  refine Sim.ntB ((litK_ref hX k).simG hS (.refl m)) fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  exact Sim.ntRet ((bleTrue_ref hX (r1.headD 0) n).simG ⟨hS1, hl1, hn⟩ hg1) fun _ _ _ _ _ h => h

/-- **The model of `utf8_leq(n, k)`** (generated). -/
l_model utf8Leq_specW (p : Prog) (hp : p.lookup "utf8_leq" = some utf8LeqL)
  fns [hp ↦ utf8LeqW list]
  specs [callW_spec p n "lit_k", callW_spec p n "ble_true"]
  grind [arena_grind] bind ntBW

/-- **`utf8_leq(n, k)` refines `utf8Leq`**. -/
@[refines ConRon.Arena.utf8Leq]
theorem utf8Leq_ref (hX : StrStmtsProg p) (n k : Word) :
    CallRef p "utf8_leq" [n, k] (fun m s => StageR vis fe m s ∧ H n) (utf8Leq (decE n) k.toNat)
      (KeepPost vis fe decW0E) := by
  refine CallRef.of_sim (M := fun j mm => utf8LeqW p (j + 1) mm n k)
    (fun j s₀ => utf8Leq_specW p hX.lUtf8Leq (j + 1) s₀ n k) fun j m s ⟨hS, hn⟩ => ?_
  rw [utf8LeqW.arm1]; unfold utf8Leq
  refine Sim.ntB ((litK_ref hX k).simG hS (.refl m)) fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  exact Sim.ntRet ((bleTrue_ref hX n (r1.headD 0)).simG ⟨hS1, hn, hl1⟩ hg1) fun _ _ _ _ _ h => h

/-- **The model of `utf8_u(x)`** (generated). -/
l_model utf8U_specW (p : Prog) (hp : p.lookup "utf8_u" = some utf8UL)
  fns [hp ↦ utf8UW list]
  specs [callW_spec p n "pin_at", callW_spec p n "nat_ap1"]
  grind [arena_grind] bind ntBW

/-- **`utf8_u(x)` refines `utf8U`**: `UInt8.ofNat x`. -/
@[refines ConRon.Arena.utf8U]
theorem utf8U_ref (hX : StrStmtsProg p) (x : Word) :
    CallRef p "utf8_u" [x] (fun m s => StageR vis fe m s ∧ H x) (utf8U (decE x))
      (KeepPost vis fe decW0E) := by
  refine CallRef.of_sim (M := fun j mm => utf8UW p (j + 1) mm x)
    (fun j s₀ => utf8U_specW p hX.lUtf8U (j + 1) s₀ x) fun j m s ⟨hS, hx⟩ => ?_
  rw [utf8UW.arm1]; unfold utf8U
  refine Sim.ntB ((pinSlot_ref p hX.lPinAt 60 pinUInt8OfNat rfl).simG hS (.refl m))
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  exact Sim.ntRet ((natAp1_ref hX.toNatEqProg (r1.headD 0) x).simG ⟨hS1, hl1, hx⟩ hg1)
    fun _ _ _ _ _ h => h


/-- **The model of `utf8_byte(n, d, m, k)`** (generated). -/
l_model utf8Byte_specW (p : Prog) (hp : p.lookup "utf8_byte" = some utf8ByteL)
  fns [hp ↦ utf8ByteW list]
  specs [callW_spec p n "lit_k", callW_spec p n "pin_at", callW_spec p n "nat_ap2",
    callW_spec p n "utf8_u"]
  grind [arena_grind] bind ntBW

/-- **The model of `cert_utf8_valid(bs)`** (generated). -/
l_model utf8Valid_specW (p : Prog) (hp : p.lookup "cert_utf8_valid" = some utf8ValidL)
  fns [hp ↦ utf8ValidW list]
  specs [callW_spec p n "pin_at", callW_spec p n "byte_array_of_list", callW_spec p n "nat_ap1"]
  grind [arena_grind] bind ntBW

/-- **The model of `list_u8_ty()`** (generated). -/
l_model listU8Ty_specW (p : Prog) (hp : p.lookup "list_u8_ty" = some listU8TyL)
  fns [hp ↦ listU8TyW list]
  specs [callW_spec p n "pin_at", callW_spec p n "const_e_zero", callW_spec p n "const_e",
    callW_spec p n "mk_app"]
  grind [arena_grind] bind ntBW

/-- **The model of `utf8_range_hyps(n)`** (generated). -/
l_model utf8RangeHyps_specW (p : Prog) (hp : p.lookup "utf8_range_hyps" = some utf8RangeHypsL)
  fns [hp ↦ utf8RangeHypsW list]
  specs [callW_spec p n "utf8_leq", callW_spec p n "utf8_geq", callW_spec p n "iw_alloc"]
  grind [arena_grind] bind ntBW

/-- **The model of `utf8_range_bytes(n)`** (generated). -/
l_model utf8RangeBytes_specW (p : Prog) (hp : p.lookup "utf8_range_bytes" = some utf8RangeBytesL)
  fns [hp ↦ utf8RangeBytesW list]
  specs [callW_spec p n "utf8_u", callW_spec p n "utf8_byte", callW_spec p n "iw_alloc"]
  grind [arena_grind] bind ntBW

/-- **The model of `range_rec(ho, hl, bo, bl)`** (generated). -/
l_model rangeRec_specW (p : Prog) (hp : p.lookup "range_rec" = some rangeRec)
  fns [hp ↦ rangeRecW list]
  specs [callW_spec p n "iw_alloc"]
  grind [arena_grind] bind ntBW

/-- **The model of `utf8_ranges(n)`** (generated). -/
l_model utf8Ranges_specW (p : Prog) (hp : p.lookup "utf8_ranges" = some utf8RangesL)
  fns [hp ↦ utf8RangesW list]
  specs [callW_spec p n "utf8_range_hyps", callW_spec p n "utf8_range_bytes",
    callW_spec p n "iw_alloc", callW_spec p n "range_rec"]
  grind [arena_grind] bind ntBW

/-- **The model of `bytes_onto(o, l, t)`** (generated). -/
l_model bytesOnto_specW (p : Prog) (hp : p.lookup "bytes_onto" = some bytesOntoL)
  fns [hp ↦ bytesOntoW list]
  specs [callW_spec p n "bytes_onto", callW_spec p n "byte_list_cons"]
  grind [arena_grind] bind ntBW

/-- **The model of `stmt4(vars, ho, hl, concl)`** (generated). -/
l_model stmt4_specW (p : Prog) (hp : p.lookup "stmt4" = some stmt4)
  fns [hp ↦ stmt4W list]
  specs [callW_spec p n "iw_alloc"]
  grind [arena_grind] bind ntBW

/-- **The model of `str_cert_steps(l, vl, ro, rl, dst)`** (generated). -/
l_model strCertSteps_specW (p : Prog) (hp : p.lookup "str_cert_steps" = some strCertStepsL)
  fns [hp ↦ strCertStepsW list]
  specs [callW_spec p n "bytes_onto", callW_spec p n "cert_utf8_valid", callW_spec p n "mk_forall",
    callW_spec p n "stmt4", callW_spec p n "str_cert_steps"]
  grind [arena_grind] bind ntBW

/-- **The model of `str_cert_stmts()`** (generated). -/
l_model strCertStmts_specW (p : Prog) (hp : p.lookup "str_cert_stmts" = some strCertStmtsL)
  fns [hp ↦ strCertStmtsW list]
  specs [callW_spec p n "nat_var", callW_spec p n "list_u8_ty", callW_spec p n "intern_fvar",
    callW_spec p n "byte_list_nil", callW_spec p n "cert_utf8_valid", callW_spec p n "utf8_ranges",
    callW_spec p n "iw_alloc", callW_spec p n "stmt4", callW_spec p n "str_cert_steps"]
  grind [arena_grind] bind ntBW

/-- **The model of `str_cert_applied(proof, vars, ho, hl)`** (generated). -/
l_model strCertApplied_specW (p : Prog) (hp : p.lookup "str_cert_applied" = some strCertAppliedL)
  fns [hp ↦ strCertAppliedW list]
  specs [callW_spec p n "nat_var", callW_spec p n "list_u8_ty", callW_spec p n "intern_fvar",
    callW_spec p n "mk_app"]
  grind [arena_grind] bind ntBW

end pieces

end L.Ind
