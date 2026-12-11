module

public import ConAgua.Arena.DeclByteBase
public import ConAgua.Arena.DeclDivModSpec.EqAt1
public import ConAgua.Arena.DeclArmsStr
import ConAgua.Arena.DeclByteEqs
import ConAgua.Arena.DeclDivModSpec.BoolCtorTyped
import ConAgua.Arena.DeclDivModSpec.Cons
import ConAgua.Arena.IndCopy2
import ConAgua.Arena.DeclNatGate
import ConAgua.Arena.IndInstallSpec.DomsW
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

/-- **`utf8_byte(n, d, m, k)` refines `utf8Byte`**: the quotient `Nat.div n (lit d)` unless
`d = 1`, then `Nat.mod`, `Nat.add`, `UInt8.ofNat`. -/
@[refines ConRon.Arena.utf8Byte]
theorem utf8Byte_ref (hX : StrStmtsProg p) (n d mw k : Word) :
    CallRef p "utf8_byte" [n, d, mw, k] (fun m s => StageR vis fe m s ∧ H n)
      (utf8Byte (decE n) d.toNat mw.toNat k.toNat) (KeepPost vis fe decW0E) := by
  have hM := hX.toMasterProg
  -- the rest after the quotient `q`
  have rest : ∀ (j : Nat) (m0 m1 : Mem) (s1 : AState) (q : Word), StageR vis fe m1 s1 → H q →
      IWGrow m0 m1 → Sim (utf8ByteW.j1 p j mw k q m1)
        (do
          let lm ← litK mw.toNat
          let mo ← natModName
          let r ← natAp2 mo (decE q) lm
          let lk ← litK k.toNat
          let ad ← natAddName
          let s ← natAp2 ad r lk
          utf8U s) s1 (KG vis fe m0 decW0E) := by
    intro j m0 m1 s1 q hS1 hq hg1
    unfold utf8ByteW.j1
    refine Sim.ntB ((litK_ref hX mw).simG hS1 hg1) fun r1 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
    refine Sim.ntB ((pinSlot_ref p hM.lPinAt 22 natModName rfl).simG hS2 hg2)
      fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
    refine Sim.ntB ((natAp2_ref hX.toNatEqProg (r3.headD 0) q (r1.headD 0)).simG
      ⟨hS3, hl3, hq, hl2⟩ hg3) fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
    refine Sim.ntB ((litK_ref hX k).simG hS4 hg4) fun r5 _ m5 a5 ⟨hS5, hg5, hl5, rfl⟩ => ?_
    refine Sim.ntB ((pinSlot_ref p hM.lPinAt 15 natAddName rfl).simG hS5 hg5)
      fun r6 _ m6 a6 ⟨hS6, hg6, hl6, rfl⟩ => ?_
    refine Sim.ntB ((natAp2_ref hX.toNatEqProg (r6.headD 0) (r4.headD 0) (r5.headD 0)).simG
      ⟨hS6, hl6, hl4, hl5⟩ hg6) fun r7 _ m7 a7 ⟨hS7, hg7, hl7, rfl⟩ => ?_
    exact Sim.ntRet ((utf8U_ref hX (r7.headD 0)).simG ⟨hS7, hl7⟩ hg7) fun _ _ _ _ _ h => h
  refine CallRef.of_sim (M := fun j mm => utf8ByteW p (j + 1) mm n d mw k)
    (fun j s₀ => utf8Byte_specW p hX.lUtf8Byte (j + 1) s₀ n d mw k) fun j m s ⟨hS, hn⟩ => ?_
  by_cases hd : d = 1
  · rw [utf8ByteW.arm2 _ _ _ _ _ _ _ hd]
    have hd' : (d.toNat == 1) = true := by subst hd; rfl
    unfold utf8Byte
    simp only [hd', ↓reduceIte, pure_bind]
    exact (rest j m m s n hS hn (.refl m)).mono fun _ _ _ _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩
  rw [utf8ByteW.arm1 _ _ _ _ _ _ _ hd]
  have hd' : (d.toNat == 1) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact fun e => hd (UInt64.toNat_inj.mp (by rw [e]; rfl))
  unfold utf8Byte
  simp only [hd', Bool.false_eq_true, ↓reduceIte]
  refine Sim.ntB ((litK_ref hX d).simG hS (.refl m)) fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 21 natDivName rfl).simG hS1 hg1)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  refine Sim.ntB ((natAp2_ref hX.toNatEqProg (r2.headD 0) n (r1.headD 0)).simG
    ⟨hS2, hl2, hn, hl1⟩ hg2) fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  exact rest j m m3 a3 (r3.headD 0) hS3 hl3 hg3

/-- **`cert_utf8_valid(bs)` refines `utf8Valid`**: `ByteArray.IsValidUTF8` of the byte array of
the list `bs`. -/
@[refines ConRon.Arena.utf8Valid]
theorem utf8Valid_ref (hX : StrStmtsProg p) (bs : Word) :
    CallRef p "cert_utf8_valid" [bs] (StageR vis fe) (utf8Valid (decE bs))
      (KeepPost vis fe decW0E) := by
  refine CallRef.of_sim (M := fun j mm => utf8ValidW p (j + 1) mm bs)
    (fun j s₀ => utf8Valid_specW p hX.lUtf8Valid (j + 1) s₀ bs) fun j m s hS => ?_
  rw [utf8ValidW.arm1]; unfold utf8Valid
  refine Sim.ntB ((pinSlot_ref p hX.lPinAt 55 pinByteArrayIsValidUtf8 rfl).simG hS (.refl m))
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((byteArrayOfList_ref hX.toByteBaseProg bs).simG hS1 hg1)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  exact Sim.ntRet ((natAp1_ref hX.toNatEqProg (r1.headD 0) (r2.headD 0)).simG ⟨hS2, hl1, hl2⟩ hg2)
    fun _ _ _ _ _ h => h

/-- **`list_u8_ty()` refines `listU8Ty`**: `List.{0} UInt8`. -/
@[refines ConRon.Arena.listU8Ty]
theorem listU8Ty_ref (hX : StrStmtsProg p) :
    CallRef p "list_u8_ty" [] (StageR vis fe) listU8Ty (KeepPost vis fe decW0E) := by
  refine CallRef.of_sim (M := fun j mm => listU8TyW p (j + 1) mm)
    (fun j s₀ => listU8Ty_specW p hX.lListU8Ty (j + 1) s₀) fun j m s hS => ?_
  rw [listU8TyW.arm1]; unfold listU8Ty
  have hM := hX.toMasterProg
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 7 pinList rfl).simG hS (.refl m))
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((constEZero_ref hX.toByteBaseProg (r1.headD 0)).simG ⟨hS1, hl1⟩ hg1)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 59 pinUInt8 rfl).simG hS2 hg2)
    fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  refine Sim.ntB ((constE_ref hM (r3.headD 0)).simG ⟨hS3, hl3⟩ hg3)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  exact Sim.ntRet ((mkApp_ref hM (r2.headD 0) (r4.headD 0)).simG hS4 hg4) fun _ _ _ _ _ h => h

/-! ## Records in `IW` -/

/-- **The words `ws` at `IW[q ‥ q + ws.length)`**, below the top. -/
def WordsAt (m : Mem) (q : Nat) (ws : List Word) : Prop :=
  q + ws.length ≤ iwTop m ∧ ∀ j < ws.length, iwA m (q + j) = ws[j]?

theorem WordsAt.grow {m m' : Mem} {q : Nat} {ws : List Word} (h : WordsAt m q ws) (hg : IWGrow m m') :
    WordsAt m' q ws := by
  refine ⟨Nat.le_trans h.1 hg.iw, fun j hj => ?_⟩
  have := h.2 j hj
  simp only [iwA, aread_apply] at this ⊢
  rw [hg.iwGet _ (by have := h.1; omega)]; exact this

theorem WordsAt.of_post {m m' : Mem} {r ws : List Word} (h : RecPost m m' r ws) :
    WordsAt m' (r.headD 0).toNat ws := by
  have hq : (r.headD 0).toNat = iwTop m := by rw [h.1]; rfl
  refine ⟨by rw [hq, h.2.2.2.1]; exact Nat.le_refl _, fun j hj => ?_⟩
  rw [hq]
  simpa [iwA] using h.2.2.2.2 j hj

theorem WordsAt.rd {m : Mem} {q : Nat} {ws : List Word} (h : WordsAt m q ws) {j : Nat}
    (hj : j < ws.length) {x : Word} (hx : x.toNat = q + j) : rdW (m.arr64 IW) x = ws[j] :=
  rdW_iw_of (by rw [h.2 j hj]; exact List.getElem?_eq_getElem hj) hx

/-- A slice of a record of handle words decodes to its words. -/
theorem WordsAt.dec {κ : IdxKind} {m : Mem} {q : Nat} {ws : List Word} (h : WordsAt m q ws)
    (hH : ∀ w ∈ ws, H w) (i k : Nat) (hk : i + k ≤ ws.length) :
    (decHL m (q + i) k : Option (List (Idx κ))) = some (((ws.drop i).take k).map decI) := by
  have hlen : ((ws.drop i).take k).length = k := by simp; omega
  have := decHL_words (k := κ) m ((ws.drop i).take k) (q + i)
    (fun w hw => hH w (List.mem_of_mem_drop (List.mem_of_mem_take hw)))
    (fun j hj => by
      rw [hlen] at hj
      rw [Nat.add_assoc, h.2 (i + j) (by omega)]
      simp [List.getElem?_drop, hj])
  rwa [hlen] at this

/-- `iw_alloc(k)` then the words `ws` written at the old top: a record. -/
theorem recPost_alloc {m m1 : Mem} {r : List Word} {k : Word} {ws : List Word}
    (hk : k.toNat = ws.length) (hI : IWOK m)
    (h : r.headD 0 = rdW (m.arr64 CTL) 200 ∧ m1 = allocMem m k ∧ StKeep m m1 ∧
      iwTop m + k.toNat ≤ (m.arr64 IW).size ∧ iwTop m1 = iwTop m + k.toNat) :
    RecPost m (wrIW m1 (r.headD 0) ws) [r.headD 0] ws := by
  obtain ⟨h1, rfl, -, hroom, -⟩ := h
  rw [h1]
  exact recPost_wr m ws k hk hI (by rw [← hk]; exact hroom)

/-- **The lists `xs` laid out flat at `q`**: list `i` is the `IW` slice at `q + (ks.take i).sum`
of length `ks[i]` (`utf8_range_hyps`', `utf8_range_bytes`' records). -/
def FlatAt (ks : List Nat) (m : Mem) (q : Nat) (xs : List (List EIdx)) : Prop :=
  q + ks.sum ≤ iwTop m ∧ xs.length = ks.length ∧ ∀ i (hi : i < ks.length) (hx : i < xs.length),
    decHL m (q + (ks.take i).sum) ks[i] = some xs[i]

theorem sum_take_get_le : ∀ (ks : List Nat) (i : Nat) (hi : i < ks.length),
    (ks.take i).sum + ks[i] ≤ ks.sum
  | _ :: _, 0, _ => by simp
  | k :: ks, i + 1, hi => by
    have := sum_take_get_le ks i (by simpa using hi)
    simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]
    omega

theorem FlatAt.grow {ks : List Nat} {m m' : Mem} {q : Nat} {xs : List (List EIdx)}
    (h : FlatAt ks m q xs) (hg : IWGrow m m') : FlatAt ks m' q xs := by
  refine ⟨Nat.le_trans h.1 hg.iw, h.2.1, fun i hi hx => ?_⟩
  have hs := sum_take_get_le ks i hi
  rw [decHL_grow hg (by have := h.1; omega)]
  exact h.2.2 i hi hx

/-- The result word of a builder that returns a `FlatAt` record. -/
def decFlat (ks : List Nat) (m : Mem) (r : List Word) (xs : List (List EIdx)) : Prop :=
  FlatAt ks m (r.headD 0).toNat xs

/-- The words of a list of `KeepPost` results are handles. -/
theorem allH_cons {w : Word} {ws : List Word} (h : H w) (hs : ∀ x ∈ ws, H x) :
    ∀ x ∈ w :: ws, H x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx

theorem allH_nil : ∀ x ∈ ([] : List Word), H x := by simp

/-! ## The ranges' hypotheses and bytes -/

/-- `utf8RangeHypsGo`'s recursion over the constant `utf8Bounds`, unrolled. -/
theorem utf8RangeHyps_eq (n : EIdx) : utf8RangeHyps n = (do
    let h0 ← utf8Leq n 127
    let g1 ← utf8Geq n 128
    let h1 ← utf8Leq n 2047
    let g2 ← utf8Geq n 2048
    let h2 ← utf8Leq n 55295
    let g3 ← utf8Geq n 57344
    let h3 ← utf8Leq n 65535
    let g4 ← utf8Geq n 65536
    let h4 ← utf8Leq n 1114111
    pure [[h0], [g1, h1], [g2, h2], [g3, h3], [g4, h4]]) := by
  simp only [utf8RangeHyps, utf8RangeHypsGo, utf8Bounds, ↓reduceIte, Bool.false_eq_true,
    pure_bind, bind_assoc, List.nil_append, List.cons_append]

/-- **`utf8_range_hyps(n)` refines `utf8RangeHyps`**: the nine hypotheses in the twin's order, as
one record (`FlatAt [1, 2, 2, 2, 2]`). -/
@[refines ConRon.Arena.utf8RangeHyps]
theorem utf8RangeHyps_ref (hX : StrStmtsProg p) (n : Word) :
    CallRef p "utf8_range_hyps" [n] (fun m s => StageR vis fe m s ∧ H n)
      (utf8RangeHyps (decE n)) (fun m m' a r x =>
        KeepPost vis fe (decFlat [1, 2, 2, 2, 2]) m m' a r x ∧ iwTop m ≤ (r.headD 0).toNat) := by
  refine CallRef.of_sim (M := fun j mm => utf8RangeHypsW p (j + 1) mm n)
    (fun j s₀ => utf8RangeHyps_specW p hX.lUtf8RangeHyps (j + 1) s₀ n) fun j m s ⟨hS, hn⟩ => ?_
  rw [utf8RangeHypsW.arm1, utf8RangeHyps_eq]
  refine Sim.ntB ((utf8Leq_ref hX n 127).simG ⟨hS, hn⟩ (.refl m))
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((utf8Geq_ref hX n 128).simG ⟨hS1, hn⟩ hg1)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  refine Sim.ntB ((utf8Leq_ref hX n 2047).simG ⟨hS2, hn⟩ hg2)
    fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  refine Sim.ntB ((utf8Geq_ref hX n 2048).simG ⟨hS3, hn⟩ hg3)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  refine Sim.ntB ((utf8Leq_ref hX n 55295).simG ⟨hS4, hn⟩ hg4)
    fun r5 _ m5 a5 ⟨hS5, hg5, hl5, rfl⟩ => ?_
  refine Sim.ntB ((utf8Geq_ref hX n 57344).simG ⟨hS5, hn⟩ hg5)
    fun r6 _ m6 a6 ⟨hS6, hg6, hl6, rfl⟩ => ?_
  refine Sim.ntB ((utf8Leq_ref hX n 65535).simG ⟨hS6, hn⟩ hg6)
    fun r7 _ m7 a7 ⟨hS7, hg7, hl7, rfl⟩ => ?_
  refine Sim.ntB ((utf8Geq_ref hX n 65536).simG ⟨hS7, hn⟩ hg7)
    fun r8 _ m8 a8 ⟨hS8, hg8, hl8, rfl⟩ => ?_
  refine Sim.ntB ((utf8Leq_ref hX n 1114111).simG ⟨hS8, hn⟩ hg8)
    fun r9 _ m9 a9 ⟨hS9, hg9, hl9, rfl⟩ => ?_
  refine (iwAlloc_fref p hX.lIwAlloc 9).simB hS9.iw fun r10 m10 h10 => ?_
  have hR := recPost_alloc (ws := [r1.headD 0, r2.headD 0, r3.headD 0, r4.headD 0, r5.headD 0,
    r6.headD 0, r7.headD 0, r8.headD 0, r9.headD 0]) rfl hS9.iw h10
  have hpos : iwTop m ≤ (r10.headD 0).toNat := by
    have hq : (r10.headD 0).toNat = iwTop m9 := by
      have h := hR.1; simp only [List.headD_cons] at h; rw [h]; rfl
    rw [hq]; exact hg9.iw
  have echain : ((((((((m10.set64 IW (r10.headD 0) (r1.headD 0)).set64 IW (r10.headD 0 + 1)
      (r2.headD 0)).set64 IW (r10.headD 0 + 2) (r3.headD 0)).set64 IW (r10.headD 0 + 3)
      (r4.headD 0)).set64 IW (r10.headD 0 + 4) (r5.headD 0)).set64 IW (r10.headD 0 + 5)
      (r6.headD 0)).set64 IW (r10.headD 0 + 6) (r7.headD 0)).set64 IW (r10.headD 0 + 7)
      (r8.headD 0)).set64 IW (r10.headD 0 + 8) (r9.headD 0) =
      wrIW m10 (r10.headD 0) [r1.headD 0, r2.headD 0, r3.headD 0, r4.headD 0, r5.headD 0,
        r6.headD 0, r7.headD 0, r8.headD 0, r9.headD 0] := by
    simp only [wrIW, UInt64.add_assoc, UInt64.reduceAdd]
  rw [echain]
  have hA := WordsAt.of_post hR
  have hH := allH_cons hl1 (allH_cons hl2 (allH_cons hl3 (allH_cons hl4 (allH_cons hl5
    (allH_cons hl6 (allH_cons hl7 (allH_cons hl8 (allH_cons hl9 allH_nil))))))))
  refine Sim.ret ⟨⟨hR.2.1.2 _ _ _ hS9, hg9.trans hR.2.1.1, ?_⟩, hpos⟩
  refine ⟨hA.1, rfl, fun i hi _ => ?_⟩
  match i, hi with
  | 0, _ => simpa using hA.dec hH 0 1 (by simp)
  | 1, _ => simpa using hA.dec hH 1 2 (by simp)
  | 2, _ => simpa using hA.dec hH 3 2 (by simp)
  | 3, _ => simpa using hA.dec hH 5 2 (by simp)
  | 4, _ => simpa using hA.dec hH 7 2 (by simp)

/-- **`utf8_range_bytes(n)` refines `utf8RangeBytes`**: the seven bytes in the twin's order, written
as the five ranges' byte lists (`FlatAt [1, 2, 3, 3, 4]`). -/
@[refines ConRon.Arena.utf8RangeBytes]
theorem utf8RangeBytes_ref (hX : StrStmtsProg p) (n : Word) :
    CallRef p "utf8_range_bytes" [n] (fun m s => StageR vis fe m s ∧ H n)
      (utf8RangeBytes (decE n)) (fun m m' a r x =>
        KeepPost vis fe (decFlat [1, 2, 3, 3, 4]) m m' a r x ∧ iwTop m ≤ (r.headD 0).toNat) := by
  refine CallRef.of_sim (M := fun j mm => utf8RangeBytesW p (j + 1) mm n)
    (fun j s₀ => utf8RangeBytes_specW p hX.lUtf8RangeBytes (j + 1) s₀ n) fun j m s ⟨hS, hn⟩ => ?_
  rw [utf8RangeBytesW.arm1]; unfold utf8RangeBytes
  refine Sim.ntB ((utf8U_ref hX n).simG ⟨hS, hn⟩ (.refl m))
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((utf8Byte_ref hX n 1 64 128).simG ⟨hS1, hn⟩ hg1)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  refine Sim.ntB ((utf8Byte_ref hX n 64 64 128).simG ⟨hS2, hn⟩ hg2)
    fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  refine Sim.ntB ((utf8Byte_ref hX n 4096 64 128).simG ⟨hS3, hn⟩ hg3)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  refine Sim.ntB ((utf8Byte_ref hX n 64 32 192).simG ⟨hS4, hn⟩ hg4)
    fun r5 _ m5 a5 ⟨hS5, hg5, hl5, rfl⟩ => ?_
  refine Sim.ntB ((utf8Byte_ref hX n 4096 16 224).simG ⟨hS5, hn⟩ hg5)
    fun r6 _ m6 a6 ⟨hS6, hg6, hl6, rfl⟩ => ?_
  refine Sim.ntB ((utf8Byte_ref hX n 262144 8 240).simG ⟨hS6, hn⟩ hg6)
    fun r7 _ m7 a7 ⟨hS7, hg7, hl7, rfl⟩ => ?_
  refine (iwAlloc_fref p hX.lIwAlloc 13).simB hS7.iw fun r8 m8 h8 => ?_
  have hR := recPost_alloc (ws := [r1.headD 0, r5.headD 0, r2.headD 0, r6.headD 0, r3.headD 0,
    r2.headD 0, r6.headD 0, r3.headD 0, r2.headD 0, r7.headD 0, r4.headD 0, r3.headD 0,
    r2.headD 0]) rfl hS7.iw h8
  have hpos : iwTop m ≤ (r8.headD 0).toNat := by
    have hq : (r8.headD 0).toNat = iwTop m7 := by
      have h := hR.1; simp only [List.headD_cons] at h; rw [h]; rfl
    rw [hq]; exact hg7.iw
  have echain : ((((((((((((m8.set64 IW (r8.headD 0) (r1.headD 0)).set64 IW (r8.headD 0 + 1)
      (r5.headD 0)).set64 IW (r8.headD 0 + 2) (r2.headD 0)).set64 IW (r8.headD 0 + 3)
      (r6.headD 0)).set64 IW (r8.headD 0 + 4) (r3.headD 0)).set64 IW (r8.headD 0 + 5)
      (r2.headD 0)).set64 IW (r8.headD 0 + 6) (r6.headD 0)).set64 IW (r8.headD 0 + 7)
      (r3.headD 0)).set64 IW (r8.headD 0 + 8) (r2.headD 0)).set64 IW (r8.headD 0 + 9)
      (r7.headD 0)).set64 IW (r8.headD 0 + 10) (r4.headD 0)).set64 IW (r8.headD 0 + 11)
      (r3.headD 0)).set64 IW (r8.headD 0 + 12) (r2.headD 0) =
      wrIW m8 (r8.headD 0) [r1.headD 0, r5.headD 0, r2.headD 0, r6.headD 0, r3.headD 0,
        r2.headD 0, r6.headD 0, r3.headD 0, r2.headD 0, r7.headD 0, r4.headD 0, r3.headD 0,
        r2.headD 0] := by
    simp only [wrIW, UInt64.add_assoc, UInt64.reduceAdd]
  rw [echain]
  have hA := WordsAt.of_post hR
  have hH := allH_cons hl1 (allH_cons hl5 (allH_cons hl2 (allH_cons hl6 (allH_cons hl3
    (allH_cons hl2 (allH_cons hl6 (allH_cons hl3 (allH_cons hl2 (allH_cons hl7 (allH_cons hl4
    (allH_cons hl3 (allH_cons hl2 allH_nil))))))))))))
  refine Sim.ret ⟨⟨hR.2.1.2 _ _ _ hS7, hg7.trans hR.2.1.1, ?_⟩, hpos⟩
  refine ⟨hA.1, rfl, fun i hi _ => ?_⟩
  match i, hi with
  | 0, _ => simpa using hA.dec hH 0 1 (by simp)
  | 1, _ => simpa using hA.dec hH 1 2 (by simp)
  | 2, _ => simpa using hA.dec hH 3 3 (by simp)
  | 3, _ => simpa using hA.dec hH 6 3 (by simp)
  | 4, _ => simpa using hA.dec hH 9 4 (by simp)

/-! ## The ranges -/

/-- **`range_rec(ho, hl, bo, bl)` writes the record `[ho, hl, bo, bl]`.** -/
theorem rangeRec_fref (hX : StrStmtsProg p) (ho hl bo bl : Word) :
    FRef p "range_rec" [ho, hl, bo, bl] (fun m => IWOK m)
      (fun m m' r => RecPost m m' r [ho, hl, bo, bl]) := by
  refine FRef.of_succ fun k m r m' hI hc => ?_
  obtain ⟨s', rfl, -, hw⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (rangeRec_specW p hX.lRangeRec (k + 1) _ ho hl bo bl) hc
  change rangeRecW p (k + 1) m ho hl bo bl = some (r, s'.mem) at hw
  rw [rangeRecW.arm1] at hw
  obtain ⟨r1, m1, h1, hw⟩ := ntBW_some hw
  have h1' := iwAlloc_fref p hX.lIwAlloc 4 k m r1 m1 hI h1
  simp only [Option.some.injEq, Prod.mk.injEq] at hw
  obtain ⟨rfl, hm⟩ := hw
  rw [← hm]
  have e : (((m1.set64 IW (r1.headD 0) ho).set64 IW (r1.headD 0 + 1) hl).set64 IW (r1.headD 0 + 2)
      bo).set64 IW (r1.headD 0 + 3) bl = wrIW m1 (r1.headD 0) [ho, hl, bo, bl] := by
    simp only [wrIW, UInt64.add_assoc, UInt64.reduceAdd]
  rw [e]
  exact recPost_alloc rfl hI h1'

/-- **`stmt4(vars, ho, hl, concl)` writes the record `[vars, ho, hl, concl]`.** -/
theorem stmt4_fref (hX : StrStmtsProg p) (v ho hl c : Word) :
    FRef p "stmt4" [v, ho, hl, c] (fun m => IWOK m)
      (fun m m' r => RecPost m m' r [v, ho, hl, c]) := by
  refine FRef.of_succ fun k m r m' hI hc => ?_
  obtain ⟨s', rfl, -, hw⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (stmt4_specW p hX.lStmt4 (k + 1) _ v ho hl c) hc
  change stmt4W p (k + 1) m v ho hl c = some (r, s'.mem) at hw
  rw [stmt4W.arm1] at hw
  obtain ⟨r1, m1, h1, hw⟩ := ntBW_some hw
  have h1' := iwAlloc_fref p hX.lIwAlloc 4 k m r1 m1 hI h1
  simp only [Option.some.injEq, Prod.mk.injEq] at hw
  obtain ⟨rfl, hm⟩ := hw
  rw [← hm]
  have e : (((m1.set64 IW (r1.headD 0) v).set64 IW (r1.headD 0 + 1) ho).set64 IW (r1.headD 0 + 2)
      hl).set64 IW (r1.headD 0 + 3) c = wrIW m1 (r1.headD 0) [v, ho, hl, c] := by
    simp only [wrIW, UInt64.add_assoc, UInt64.reduceAdd]
  rw [e]
  exact recPost_alloc rfl hI h1'

/-! ## The ranges' slice -/

/-- **`IW` below `m`'s top kept outside the window `[lo, hi)`**, the top not lowered: what the
range records' slice sees while its slots are filled one by one. -/
def KeepOut (lo hi : Nat) (m m' : Mem) : Prop :=
  iwTop m ≤ iwTop m' ∧ ∀ x, x < iwTop m → (x < lo ∨ hi ≤ x) → iwA m' x = iwA m x

theorem KeepOut.of_grow {lo hi : Nat} {m m' : Mem} (hg : IWGrow m m') : KeepOut lo hi m m' :=
  ⟨hg.iw, fun x hx _ => by simp only [iwA, aread_apply]; rw [hg.iwGet x hx]⟩

theorem KeepOut.trans {lo hi : Nat} {m₁ m₂ m₃ : Mem} (h₁ : KeepOut lo hi m₁ m₂)
    (h₂ : KeepOut lo hi m₂ m₃) : KeepOut lo hi m₁ m₃ :=
  ⟨Nat.le_trans h₁.1 h₂.1, fun x hx ho => (h₂.2 x (Nat.lt_of_lt_of_le hx h₁.1) ho).trans (h₁.2 x hx ho)⟩

theorem KeepOut.words {lo hi : Nat} {m m' : Mem} (h : KeepOut lo hi m m') {q : Nat}
    {ws : List Word} (hw : WordsAt m q ws) (hq : hi ≤ q) : WordsAt m' q ws :=
  ⟨Nat.le_trans hw.1 h.1, fun j hj => by rw [h.2 _ (by have := hw.1; omega) (by omega)]; exact hw.2 j hj⟩

theorem KeepOut.dec {lo hi : Nat} {m m' : Mem} (h : KeepOut lo hi m m') {o l : Nat}
    (hb : o + l ≤ lo) (ht : o + l ≤ iwTop m) :
    (decHL m' o l : Option (List EIdx)) = decHL m o l := by
  simp only [decHL, hslice?]
  apply L.Ind.mapM_congr_of
  intro j hj
  have hj' : j < l := List.mem_range.mp hj
  simp only [hd?]
  rw [h.2 (o + j) (by omega) (by omega)]

/-- A one-word write at `x` in `[lo, hi)`, below the top: `KeepOut`, and the slot holds the word. -/
theorem keepOut_set {lo hi : Nat} {m : Mem} (hI : IWOK m) {x w : Word} (hx : lo ≤ x.toNat)
    (hx' : x.toNat < hi) (hxt : x.toNat < iwTop m) :
    KeepOut lo hi m (m.set64 IW x w) ∧ iwA (m.set64 IW x w) x.toNat = some w ∧
      ∀ y, y ≠ x.toNat → iwA (m.set64 IW x w) y = iwA m y := by
  have hsz := hI.iwSize
  have hiw := hI.iw
  have hget := wrIW_get [w] m x
  simp only [wrIW, List.length_cons, List.length_nil, Nat.zero_add] at hget
  have hctl : (m.set64 IW x w).arr64 CTL = m.arr64 CTL := Mem.arr64_set64_ne _ _ _ _ _ (by decide)
  have htop : iwTop (m.set64 IW x w) = iwTop m := by simp only [iwTop, hctl]
  have other : ∀ y, y ≠ x.toNat → iwA (m.set64 IW x w) y = iwA m y := fun y hy => by
    simp only [iwA, aread_apply]
    rw [hget y (by omega) hsz, ite_eq_right (by omega)]
  refine ⟨⟨by rw [htop]; exact Nat.le_refl _, fun y _ hy => other y (by omega)⟩, ?_, other⟩
  simp only [iwA, aread_apply]
  rw [hget _ (by omega) hsz, ite_eq_left (by omega)]
  simp

/-- **A range record** `[ho, hl, bo, bl]` at `q`: the hypotheses' and the bytes' `IW` slices. -/
def RangeAt (m : Mem) (q : Word) (x : List EIdx × List EIdx) : Prop :=
  ∃ ho hl bo bl : Word, WordsAt m q.toNat [ho, hl, bo, bl] ∧ ho.toNat + hl.toNat ≤ iwTop m ∧
    bo.toNat + bl.toNat ≤ iwTop m ∧ decHL m ho.toNat hl.toNat = some x.1 ∧
    decHL m bo.toNat bl.toNat = some x.2

theorem RangeAt.grow {m m' : Mem} {q : Word} {x : List EIdx × List EIdx} (h : RangeAt m q x)
    (hg : IWGrow m m') : RangeAt m' q x := by
  obtain ⟨ho, hl, bo, bl, hw, h1, h2, h3, h4⟩ := h
  exact ⟨ho, hl, bo, bl, hw.grow hg, Nat.le_trans h1 hg.iw, Nat.le_trans h2 hg.iw,
    by rw [decHL_grow hg h1]; exact h3, by rw [decHL_grow hg h2]; exact h4⟩

/-- **A range record above `t`**: `RangeAt` with the record and both slices at or above `t`. -/
def RangeAbove (t : Nat) (m : Mem) (q : Word) (x : List EIdx × List EIdx) : Prop :=
  ∃ ho hl bo bl : Word, WordsAt m q.toNat [ho, hl, bo, bl] ∧ t ≤ q.toNat ∧ t ≤ ho.toNat ∧
    t ≤ bo.toNat ∧ ho.toNat + hl.toNat ≤ iwTop m ∧ bo.toNat + bl.toNat ≤ iwTop m ∧
    decHL m ho.toNat hl.toNat = some x.1 ∧ decHL m bo.toNat bl.toNat = some x.2

theorem RangeAbove.rangeAt {t : Nat} {m : Mem} {q : Word} {x : List EIdx × List EIdx}
    (h : RangeAbove t m q x) : RangeAt m q x := by
  obtain ⟨ho, hl, bo, bl, hw, -, -, -, h1, h2, d1, d2⟩ := h
  exact ⟨ho, hl, bo, bl, hw, h1, h2, d1, d2⟩

/-- **A slice of pointers** `IW[o ‥ o + l)` to records `P` of the list `xs`. -/
def PtrsL {α : Type} (P : Mem → Word → α → Prop) (m : Mem) (o l : Nat) (xs : List α) : Prop :=
  o + l ≤ iwTop m ∧ l = xs.length ∧ ∀ (j : Nat) (hj : j < xs.length), ∃ q : Word,
    iwA m (o + j) = some q ∧ P m q xs[j]

theorem PtrsL.grow {α : Type} {P : Mem → Word → α → Prop}
    (hP : ∀ m m' q x, P m q x → IWGrow m m' → P m' q x) {m m' : Mem} {o l : Nat} {xs : List α}
    (h : PtrsL P m o l xs) (hg : IWGrow m m') : PtrsL P m' o l xs := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨Nat.le_trans h1 hg.iw, h2, fun j hj => ?_⟩
  obtain ⟨q, hq, hp⟩ := h3 j hj
  refine ⟨q, ?_, hP _ _ _ _ hp hg⟩
  simp only [iwA, aread_apply] at hq ⊢; rw [hg.iwGet _ (by omega)]; exact hq

/-- A slice of pointers to records `P` is one to records `Q` that `P` implies. -/
theorem PtrsL.imp {α : Type} {P Q : Mem → Word → α → Prop} (hPQ : ∀ m q x, P m q x → Q m q x)
    {m : Mem} {o l : Nat} {xs : List α} (h : PtrsL P m o l xs) : PtrsL Q m o l xs :=
  ⟨h.1, h.2.1, fun j hj => by obtain ⟨q, hq, hp⟩ := h.2.2 j hj; exact ⟨q, hq, hPQ _ _ _ hp⟩⟩

/-- The result words `(o, l)` of a slice of pointers. -/
def decPtrs {α : Type} (P : Mem → Word → α → Prop) (m : Mem) (r : List Word) (xs : List α) :
    Prop :=
  PtrsL P m (r.headD 0).toNat (r.tail.headD 0).toNat xs

/-- **One range record and its slot**: `range_rec` (`rangeRec_fref`), then its pointer written
into slot `x` of the slots' window `[o, o + 5)` (`m2`'s top `o`, the slots allocated). -/
theorem rangeSlot_step (hX : StrStmtsProg p) {m2 m : Mem} {s : AState} {o x : Word} {i : Nat}
    (hS : StageR vis fe m s) (hG : IWGrow m2 m) (ho : iwTop m2 = o.toNat)
    (h5 : o.toNat + 5 ≤ iwTop m) (hi : i < 5) (hx : x.toNat = o.toNat + i) {k : Nat}
    {a b c d : Word} {r : List Word} {m' : Mem}
    (hc : callW p k "range_rec" [a, b, c, d] m = some (r, m')) :
    StageR vis fe (m'.set64 IW x (r.headD 0)) s ∧ IWGrow m2 (m'.set64 IW x (r.headD 0)) ∧
      KeepOut o.toNat (o.toNat + 5) m (m'.set64 IW x (r.headD 0)) ∧
      o.toNat + 5 ≤ iwTop (m'.set64 IW x (r.headD 0)) ∧
      WordsAt (m'.set64 IW x (r.headD 0)) (r.headD 0).toNat [a, b, c, d] ∧
      o.toNat + 5 ≤ (r.headD 0).toNat ∧
      iwA (m'.set64 IW x (r.headD 0)) x.toNat = some (r.headD 0) ∧
      ∀ y, y < iwTop m → y ≠ x.toNat → iwA (m'.set64 IW x (r.headD 0)) y = iwA m y := by
  have hR := rangeRec_fref hX a b c d k m r m' hS.iw hc
  have hq : (r.headD 0).toNat = iwTop m := by rw [hR.1]; rfl
  have hS' := hR.2.1.2 _ _ _ hS
  have hg' := hR.2.1.1
  have hW := WordsAt.of_post hR
  obtain ⟨hSw, hGw, htw, -⟩ := wrIW_above (ws := [r.headD 0]) (q := x) hS' (hG.trans hg')
    (by omega) (by have := hg'.iw; simp; omega)
  have ew : wrIW m' x [r.headD 0] = m'.set64 IW x (r.headD 0) := rfl
  rw [ew] at hSw hGw
  obtain ⟨hK, hslot, hoth⟩ := keepOut_set hS'.iw (lo := o.toNat) (hi := o.toNat + 5) (x := x) (w := r.headD 0)
    (by omega) (by omega) (by have := hg'.iw; omega)
  have hK' : KeepOut o.toNat (o.toNat + 5) m (m'.set64 IW x (r.headD 0)) :=
    (KeepOut.of_grow hg').trans hK
  refine ⟨hSw, hGw, hK', by have := hK'.1; omega, hK.words hW (by omega), by omega, hslot,
    fun y hy hne => ?_⟩
  rw [hoth y hne]
  simp only [iwA, aread_apply]; rw [hg'.iwGet y hy]

/-- A range record's facts from its words and its slices. -/
theorem rangeAt_of {m : Mem} {q ho hl bo bl : Word} {x : List EIdx × List EIdx}
    (hw : WordsAt m q.toNat [ho, hl, bo, bl]) (h1 : ho.toNat + hl.toNat ≤ iwTop m)
    (h2 : bo.toNat + bl.toNat ≤ iwTop m) (h3 : decHL m ho.toNat hl.toNat = some x.1)
    (h4 : decHL m bo.toNat bl.toNat = some x.2) : RangeAt m q x :=
  ⟨ho, hl, bo, bl, hw, h1, h2, h3, h4⟩

/-- `FlatAt`'s chunk `i`, at offset `off` given as a word. -/
theorem FlatAt.chunk {ks : List Nat} {m m' : Mem} {q : Word} {xs : List (List EIdx)}
    (h : FlatAt ks m q.toNat xs) (hg : IWGrow m m') (i : Nat) (hi : i < ks.length)
    (hx : i < xs.length) (off ln : Word) (hoff : off.toNat = (ks.take i).sum)
    (hlen : ln.toNat = ks[i]) :
    (q + off).toNat + ln.toNat ≤ iwTop m' ∧ decHL m' (q + off).toNat ln.toNat = some xs[i] := by
  have hs := sum_take_get_le ks i hi
  have hb := h.1
  have hlt : iwTop m < 2 ^ 64 := UInt64.toNat_lt _
  have e : (q + off).toNat = q.toNat + (ks.take i).sum := by
    rw [L.toNat_add_of_lt _ _ (by omega), hoff]
  rw [e, hlen]
  refine ⟨by have := hg.iw; omega, ?_⟩
  rw [decHL_grow hg (by omega)]
  exact h.2.2 i hi hx

/-- **A range record from its words**: chunk `j` of the hypotheses' and of the bytes' records, all
at or above `t`. -/
theorem rangeSlot_final {t : Nat} {mH mB mf : Mem} {q1 q2 : Word} {hs bs : List (List EIdx)}
    (hH : FlatAt [1, 2, 2, 2, 2] mH q1.toNat hs) (gH : IWGrow mH mf)
    (hB : FlatAt [1, 2, 3, 3, 4] mB q2.toNat bs) (gB : IWGrow mB mf) {j : Nat} (hj : j < 5)
    {offH lnH offB lnB rj : Word} (hw : WordsAt mf rj.toNat [q1 + offH, lnH, q2 + offB, lnB])
    (hoffH : offH.toNat = ([1, 2, 2, 2, 2].take j).sum) (hlnH : lnH.toNat = [1, 2, 2, 2, 2][j])
    (hoffB : offB.toNat = ([1, 2, 3, 3, 4].take j).sum) (hlnB : lnB.toNat = [1, 2, 3, 3, 4][j])
    (ht1 : t ≤ q1.toNat) (ht2 : t ≤ q2.toNat) (htr : t ≤ rj.toNat) :
    RangeAbove t mf rj (hs[j]'(by rw [hH.2.1]; exact hj), bs[j]'(by rw [hB.2.1]; exact hj)) := by
  obtain ⟨b1, d1⟩ := hH.chunk gH j hj (by rw [hH.2.1]; exact hj) offH lnH hoffH hlnH
  obtain ⟨b2, d2⟩ := hB.chunk gB j hj (by rw [hB.2.1]; exact hj) offB lnB hoffB hlnB
  have s1 := sum_take_get_le [1, 2, 2, 2, 2] j (by simpa using hj)
  have s2 := sum_take_get_le [1, 2, 3, 3, 4] j (by simpa using hj)
  have hH1 := hH.1
  have hB1 := hB.1
  have l1 : iwTop mH < 2 ^ 64 := UInt64.toNat_lt _
  have l2 : iwTop mB < 2 ^ 64 := UInt64.toNat_lt _
  have e1 : (q1 + offH).toNat = q1.toNat + offH.toNat := L.toNat_add_of_lt _ _ (by
    simp only [List.sum_cons, List.sum_nil] at hH1 s1; omega)
  have e2 : (q2 + offB).toNat = q2.toNat + offB.toNat := L.toNat_add_of_lt _ _ (by
    simp only [List.sum_cons, List.sum_nil] at hB1 s2; omega)
  exact ⟨_, _, _, _, hw, htr, by omega, by omega, b1, b2, d1, d2⟩

/-- **`utf8_ranges(n)` refines `utf8Ranges`**: the hypotheses' and the bytes' records, then the
five range records `[ho, hl, bo, bl]` into a fresh slice of five pointers; the records, their
slices and the pointers' slice all fresh, at or above the call's top (`RangeAbove`). -/
@[refines ConRon.Arena.utf8Ranges]
theorem utf8Ranges_ref (hX : StrStmtsProg p) (n : Word) :
    CallRef p "utf8_ranges" [n] (fun m s => StageR vis fe m s ∧ H n) (utf8Ranges (decE n))
      (fun m m' a' r x => StageR vis fe m' a' ∧ IWGrow m m' ∧
        PtrsL (RangeAbove (iwTop m)) m' (r.headD 0).toNat (r.tail.headD 0).toNat x ∧
        iwTop m ≤ (r.headD 0).toNat ∧ r.tail.headD 0 = 5) := by
  refine CallRef.of_sim (M := fun j mm => utf8RangesW p (j + 1) mm n)
    (fun j s₀ => utf8Ranges_specW p hX.lUtf8Ranges (j + 1) s₀ n) fun j m s ⟨hS, hn⟩ => ?_
  rw [utf8RangesW.arm1]; unfold utf8Ranges
  refine Sim.ntB ((utf8RangeHyps_ref hX n).sim ⟨hS, hn⟩)
    fun r1 hs m1 a1 ⟨⟨hS1, hg1, hF1⟩, hp1⟩ => ?_
  refine Sim.ntB ((utf8RangeBytes_ref hX n).sim ⟨hS1, hn⟩)
    fun r2 bs m2 a2 ⟨⟨hS2, hg2, hF2⟩, hp2⟩ => ?_
  intro rf mf e
  obtain ⟨r3, m3, c3, e⟩ := ntBW_some e
  obtain ⟨hq3, -, hk3, -, ht3⟩ := iwAlloc_fref p hX.lIwAlloc 5 j m2 r3 m3 hS2.iw c3
  obtain ⟨r4, m4, c4, e⟩ := ntBW_some e
  obtain ⟨r5, m5, c5, e⟩ := ntBW_some e
  obtain ⟨r6, m6, c6, e⟩ := ntBW_some e
  obtain ⟨r7, m7, c7, e⟩ := ntBW_some e
  obtain ⟨r8, m8, c8, e⟩ := ntBW_some e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  refine ⟨_, a2, rfl, ?_⟩
  have hot : iwTop m2 = (r3.headD 0).toNat := by rw [hq3]; rfl
  have hS3 := hk3.2 _ _ _ hS2
  have ht3' : iwTop m3 = (r3.headD 0).toNat + 5 := by rw [ht3, hot]; rfl
  have hlt : iwTop m3 < 2 ^ 64 := UInt64.toNat_lt _
  have hx : ∀ k : Word, k.toNat < 5 → (r3.headD 0 + k).toNat = (r3.headD 0).toNat + k.toNat :=
    fun k hk => L.toNat_add_of_lt _ _ (by omega)
  obtain ⟨S4, G4, K4, T4, W4, B4, L4, P4⟩ := rangeSlot_step hX hS3 hk3.1 hot (by omega) (i := 0)
    (x := r3.headD 0) (by omega) (by simp) c4
  obtain ⟨S5, G5, K5, T5, W5, B5, L5, P5⟩ := rangeSlot_step hX S4 G4 hot T4 (i := 1)
    (x := r3.headD 0 + 1) (by omega) (hx 1 (by decide)) c5
  obtain ⟨S6, G6, K6, T6, W6, B6, L6, P6⟩ := rangeSlot_step hX S5 G5 hot T5 (i := 2)
    (x := r3.headD 0 + 2) (by omega) (hx 2 (by decide)) c6
  obtain ⟨S7, G7, K7, T7, W7, B7, L7, P7⟩ := rangeSlot_step hX S6 G6 hot T6 (i := 3)
    (x := r3.headD 0 + 3) (by omega) (hx 3 (by decide)) c7
  obtain ⟨S8, G8, K8, T8, W8, B8, L8, P8⟩ := rangeSlot_step hX S7 G7 hot T7 (i := 4)
    (x := r3.headD 0 + 4) (by omega) (hx 4 (by decide)) c8
  have htop : iwTop m ≤ (r3.headD 0).toNat := by have := hg1.iw; have := hg2.iw; omega
  have ht1 : iwTop m ≤ (r1.headD 0).toNat := hp1
  have ht2 : iwTop m ≤ (r2.headD 0).toNat := by have := hg1.iw; omega
  refine ⟨S8, hg1.trans (hg2.trans G8), ?_, by simpa using htop, rfl⟩
  have hlh : hs.length = 5 := hF1.2.1
  have hlb : bs.length = 5 := hF2.2.1
  have gH := hg2.trans G8
  have gB : IWGrow m2 _ := G8
  simp only [List.headD_cons, List.tail_cons]
  refine ⟨T8, by simp [hlh, hlb], fun jj hjj => ?_⟩
  have hjj5 : jj < 5 := by simpa [hlh, hlb] using hjj
  have ho5 : ∀ k : Word, k.toNat < 5 → (r3.headD 0 + k).toNat < iwTop m3 := fun k hk => by
    rw [hx k hk]; omega
  rw [List.getElem_zip]
  match jj, hjj5 with
  | 0, _ =>
    have W4' : WordsAt (m4.set64 IW (r3.headD 0) (r4.headD 0)) (r4.headD 0).toNat [r1.headD 0 + 0, 1, r2.headD 0 + 0, 1] := by
      simpa using W4
    refine ⟨r4.headD 0, ?_, rangeSlot_final hF1 gH hF2 gB (j := 0) (by decide)
      (((((K5.trans K6).trans K7).trans K8).words W4' B4)) rfl rfl rfl rfl ht1 ht2 (by omega)⟩
    rw [Nat.add_zero, P8 _ (by omega) (by rw [hx 4 (by decide)]; simp),
      P7 _ (by omega) (by rw [hx 3 (by decide)]; simp),
      P6 _ (by omega) (by rw [hx 2 (by decide)]; simp),
      P5 _ (by omega) (by rw [hx 1 (by decide)]; simp)]
    simpa using L4
  | 1, _ =>
    refine ⟨r5.headD 0, ?_, rangeSlot_final hF1 gH hF2 gB (j := 1) (by decide)
      ((((K6.trans K7).trans K8).words W5 B5)) rfl rfl rfl rfl ht1 ht2 (by omega)⟩
    rw [P8 _ (by omega) (by rw [hx 4 (by decide)]; simp),
      P7 _ (by omega) (by rw [hx 3 (by decide)]; simp),
      P6 _ (by omega) (by rw [hx 2 (by decide)]; simp)]
    rw [hx 1 (by decide)] at L5; exact L5
  | 2, _ =>
    refine ⟨r6.headD 0, ?_, rangeSlot_final hF1 gH hF2 gB (j := 2) (by decide)
      (((K7.trans K8).words W6 B6)) rfl rfl rfl rfl ht1 ht2 (by omega)⟩
    rw [P8 _ (by omega) (by rw [hx 4 (by decide)]; simp),
      P7 _ (by omega) (by rw [hx 3 (by decide)]; simp)]
    rw [hx 2 (by decide)] at L6; exact L6
  | 3, _ =>
    refine ⟨r7.headD 0, ?_, rangeSlot_final hF1 gH hF2 gB (j := 3) (by decide)
      ((K8.words W7 B7)) rfl rfl rfl rfl ht1 ht2 (by omega)⟩
    rw [P8 _ (by omega) (by rw [hx 4 (by decide)]; simp)]
    rw [hx 3 (by decide)] at L7; exact L7
  | 4, _ =>
    exact ⟨r8.headD 0, by rw [hx 4 (by decide)] at L8; exact L8,
      rangeSlot_final hF1 gH hF2 gB (j := 4) (by decide) W8 rfl rfl rfl rfl ht1 ht2 (by omega)⟩

/-! ## The statements -/

/-- **`bytes_onto(o, l, t)` refines `bytesOnto`** for the bytes `bs` of the `IW` slice `(o, l)`:
the innermost cell first, as the twin's recursion. -/
@[refines ConRon.Arena.bytesOnto]
theorem bytesOnto_ref (hX : StrStmtsProg p) (t : Word) (ht : H t) :
    ∀ (bs : List EIdx) (o l : Word), CallRef p "bytes_onto" [o, l, t]
      (fun m s => StageR vis fe m s ∧ decHL m o.toNat l.toNat = some bs ∧
        o.toNat + l.toNat ≤ iwTop m)
      (bytesOnto bs (decE t)) (KeepPost vis fe decW0E) := by
  intro bs
  induction bs with
  | nil =>
    intro o l
    refine CallRef.of_sim (M := fun j mm => bytesOntoW p (j + 1) mm o l t)
      (fun j s₀ => bytesOnto_specW p hX.lBytesOnto (j + 1) s₀ o l t) fun j m s ⟨hS, hd, _⟩ => ?_
    have hl : l = 0 := UInt64.toNat_inj.mp (by have := decHL_length m hd; simp at this ⊢; omega)
    rw [bytesOntoW.arm1 _ _ _ _ _ _ hl]
    exact Sim.ret ⟨hS, .refl m, ht, rfl⟩
  | cons b bs ih =>
    intro o l
    refine CallRef.of_sim (M := fun j mm => bytesOntoW p (j + 1) mm o l t)
      (fun j s₀ => bytesOnto_specW p hX.lBytesOnto (j + 1) s₀ o l t) fun j m s ⟨hS, hd, hb⟩ => ?_
    obtain ⟨hl0, hwlt, rfl, hrest⟩ := decHL_cons_iw hS.iw.iwSize hd
    rw [bytesOntoW.arm2 _ _ _ _ _ _ hl0]
    have hlpos : 0 < l.toNat := Nat.pos_of_ne_zero fun e => hl0 (UInt64.toNat_inj.mp (by simpa using e))
    have ho1 : (o + 1).toNat = o.toNat + 1 := by
      have := decHL_bnd m o l hd hS.iw.iwSize
      rw [UInt64.toNat_add]; simp; omega
    have hl1 : (l - 1).toNat = l.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp
    simp only [bytesOnto]
    refine Sim.ntB ((ih (o + 1) (l - 1)).simG ⟨hS, hrest, by rw [ho1, hl1]; omega⟩ (.refl m))
      fun r1 _ m1 a1 ⟨hS1, hg1, hl1', rfl⟩ => ?_
    rw [rdW_iw_grow hg1 (by omega)]
    exact Sim.ntRet ((byteListCons_ref hX.toByteBaseProg (rdW (m.arr64 IW) o) (r1.headD 0)).simG
      hS1 hg1) fun _ _ _ _ _ h => h

/-- **A certificate statement record** `[vars, ho, hl, concl]` at `q`: the variables' count, the
hypotheses' `IW` slice, the conclusion. -/
def Stmt4At (m : Mem) (q : Word) (st : Nat × List EIdx × EIdx) : Prop :=
  ∃ v ho hl c : Word, WordsAt m q.toNat [v, ho, hl, c] ∧ v.toNat = st.1 ∧
    ho.toNat + hl.toNat ≤ iwTop m ∧ decHL m ho.toNat hl.toNat = some st.2.1 ∧ H c ∧
    decE c = st.2.2

theorem Stmt4At.grow {m m' : Mem} {q : Word} {st : Nat × List EIdx × EIdx} (h : Stmt4At m q st)
    (hg : IWGrow m m') : Stmt4At m' q st := by
  obtain ⟨v, ho, hl, c, hw, h1, h2, h3, h4, h5⟩ := h
  exact ⟨v, ho, hl, c, hw.grow hg, h1, Nat.le_trans h2 hg.iw, by rw [decHL_grow hg h2]; exact h3,
    h4, h5⟩

/-- The head and the rest of a slice of pointers. -/
theorem PtrsL.cons {α : Type} {P : Mem → Word → α → Prop} {m : Mem} {o l : Word}
    {x : α} {xs : List α} (h : PtrsL P m o.toNat l.toNat (x :: xs)) :
    l ≠ 0 ∧ ∃ q : Word, rdW (m.arr64 IW) o = q ∧ iwA m o.toNat = some q ∧ P m q x ∧
      PtrsL P m (o + 1).toNat (l - 1).toNat xs ∧ (o + 1).toNat = o.toNat + 1 ∧
      (l - 1).toNat = l.toNat - 1 := by
  obtain ⟨hb, hl, hj⟩ := h
  have hl0 : l ≠ 0 := fun e => by rw [e] at hl; simp at hl
  have hlen : l.toNat = xs.length + 1 := by simpa using hl
  have ho : (o + 1).toNat = o.toNat + 1 := by
    have h1 : iwTop m < 2 ^ 64 := UInt64.toNat_lt _
    rw [UInt64.toNat_add]; simp; omega
  have hl1 : (l - 1).toNat = l.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp
  obtain ⟨q, hq, hs⟩ := hj 0 (by simp)
  refine ⟨hl0, q, rdW_iw_of (by simpa using hq) rfl, by simpa using hq, by simpa using hs, ?_, ho,
    hl1⟩
  rw [ho, hl1]
  refine ⟨by omega, by omega, fun j hj' => ?_⟩
  obtain ⟨q2, hq2, hs2⟩ := hj (j + 1) (by simpa using hj')
  exact ⟨q2, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hq2, by simpa using hs2⟩

/-- A slice of pointers from its head and its rest. -/
theorem PtrsL.cons_intro {α : Type} {P : Mem → Word → α → Prop} {m : Mem} {o l : Nat} {q : Word}
    {x : α} {xs : List α} (hq : iwA m o = some q) (hP : P m q x)
    (h : PtrsL P m (o + 1) l xs) : PtrsL P m o (l + 1) (x :: xs) := by
  obtain ⟨hb, hl, hj⟩ := h
  refine ⟨by omega, by simp [hl], fun j hj' => ?_⟩
  cases j with
  | zero => exact ⟨q, by simpa using hq, by simpa using hP⟩
  | succ j =>
    obtain ⟨q2, hq2, hs2⟩ := hj j (by simpa using hj')
    exact ⟨q2, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hq2, by simpa using hs2⟩

/-- **`str_cert_steps(l, vl, ro, rl, dst)` refines `strCertSteps l vl out`** over the ranges
`rs` (the slice `(ro, rl)` of range records below `m0`'s top): the statements `ys` appended to
`out`, their records' pointers written into `IW[dst ‥ dst + rl)` (allocated above `m0`'s top),
the rest of `IW` below the top kept. -/
@[refines ConRon.Arena.strCertSteps]
theorem strCertSteps_ref (hX : StrStmtsProg p) (l vl : Word) (hl : H l) (m0 : Mem) :
    ∀ (rs : List (List EIdx × List EIdx)) (out : List (Nat × List EIdx × EIdx)) (ro rl dst : Word),
      CallRef p "str_cert_steps" [l, vl, ro, rl, dst]
        (fun m s => StageR vis fe m s ∧ IWGrow m0 m ∧ PtrsL RangeAt m0 ro.toNat rl.toNat rs ∧
          iwTop m0 ≤ dst.toNat ∧ dst.toNat + rl.toNat ≤ iwTop m)
        (strCertSteps (decE l) (decE vl) out rs)
        (fun m m' a' _ x => StageR vis fe m' a' ∧ IWGrow m0 m' ∧
          (∀ i, i < iwTop m → (i < dst.toNat ∨ dst.toNat + rl.toNat ≤ i) → iwA m' i = iwA m i) ∧
          iwTop m ≤ iwTop m' ∧ ∃ ys, x = out ++ ys ∧ PtrsL Stmt4At m' dst.toNat rl.toNat ys) := by
  intro rs
  induction rs with
  | nil =>
    intro out ro rl dst
    refine CallRef.of_sim (M := fun j mm => strCertStepsW p (j + 1) mm l vl ro rl dst)
      (fun j s₀ => strCertSteps_specW p hX.lStrCertSteps (j + 1) s₀ l vl ro rl dst)
      fun j m s ⟨hS, hg0, hR, _, hb⟩ => ?_
    have hrl : rl = 0 := UInt64.toNat_inj.mp (by have := hR.2.1; simpa using this)
    rw [strCertStepsW.arm1 _ _ _ _ _ _ _ _ hrl]
    refine Sim.ret ⟨hS, hg0, fun _ _ _ => rfl, Nat.le_refl _, [], by simp, ?_⟩
    rw [hrl] at hb ⊢
    exact ⟨by simpa using hb, rfl, fun j hj => by simp at hj⟩
  | cons rg rs ih =>
    intro out ro rl dst
    obtain ⟨hs, bs⟩ := rg
    refine CallRef.of_sim (M := fun j mm => strCertStepsW p (j + 1) mm l vl ro rl dst)
      (fun j s₀ => strCertSteps_specW p hX.lStrCertSteps (j + 1) s₀ l vl ro rl dst)
      fun j m s ⟨hS, hg0, hR, hd0, hb⟩ => ?_
    obtain ⟨hrl0, q, hq, -, hRA, hRrest, hro1, hrl1⟩ := hR.cons
    rw [strCertStepsW.arm2 _ _ _ _ _ _ _ _ hrl0]
    obtain ⟨ho, hln, bo, bl, hw, hb1, hb2, hd1, hd2⟩ := hRA
    have hw' := hw.grow hg0
    have hlt : iwTop m < 2 ^ 64 := UInt64.toNat_lt _
    have hq4 : q.toNat + 4 ≤ iwTop m := by have := hw'.1; simpa using this
    have r0 : rdW (m.arr64 IW) ro = q := by
      rw [rdW_iw_grow hg0 (by have := hR.1; have := hR.2.1; simp at this; omega)]; exact hq
    rw [r0, hw'.rd (j := 2) (by simp) (word_add_two (by omega)),
      hw'.rd (j := 3) (by simp) (by rw [L.toNat_add_of_lt _ _ (by simp; omega)]; simp)]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, strCertSteps]
    have hdb : decHL m bo.toNat bl.toNat = some bs := by rw [decHL_grow hg0 hb2]; exact hd2
    -- the bytes onto `l`, their validity, the step
    refine Sim.ntB ((bytesOnto_ref hX l hl bs bo bl).simG ⟨hS, hdb, Nat.le_trans hb2 hg0.iw⟩
      (.refl m)) fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
    refine Sim.ntB ((utf8Valid_ref hX (r1.headD 0)).simG hS1 hg1)
      fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
    refine Sim.ntB ((mkForall_ref hX.toMasterProg vl (r2.headD 0)).simG hS2 hg2)
      fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
    -- the statement's record
    rw [rdW_iw_grow hg3 (by omega), hw'.rd (j := 0) (by simp) rfl,
      rdW_iw_grow hg3 (by rw [L.toNat_add_one_of_lt (by omega)]; omega),
      hw'.rd (j := 1) (by simp) (L.toNat_add_one_of_lt (by omega))]
    simp only [List.getElem_cons_succ, List.getElem_cons_zero]
    refine (stmt4_fref hX 2 ho hln (r3.headD 0)).simB hS3.iw fun r4 m4 hR4 => ?_
    have hS4 := hR4.2.1.2 _ _ _ hS3
    have hg4 := hR4.2.1.1
    have hq4' : (r4.headD 0).toNat = iwTop m3 := by rw [hR4.1]; rfl
    have hW4 := WordsAt.of_post hR4
    -- the pointer into the slot `dst`
    have hdst : dst.toNat < iwTop m := by
      have : rl.toNat ≠ 0 := fun e => hrl0 (UInt64.toNat_inj.mp (by simpa using e))
      omega
    obtain ⟨hSw, hGw, htw, hgetw⟩ := wrIW_above (ws := [r4.headD 0]) (q := dst) hS4
      (hg0.trans (hg3.trans hg4)) hd0 (by have := hg3.iw; have := hg4.iw; simp; omega)
    have ew : wrIW m4 dst [r4.headD 0] = m4.set64 IW dst (r4.headD 0) := rfl
    rw [ew] at hSw hGw htw hgetw
    have hd11 : (dst + 1).toNat = dst.toNat + 1 := L.toNat_add_one_of_lt (by omega)
    -- the rest
    refine Sim.ntRet ((ih (out ++ [(2, hs, decI (r3.headD 0))]) (ro + 1) (rl - 1) (dst + 1)).sim
      ⟨hSw, hGw, by rw [hro1, hrl1]; rw [hro1, hrl1] at hRrest; exact hRrest, by rw [hd11]; omega,
        by rw [hd11, hrl1, htw]; have := hg3.iw; have := hg4.iw; omega⟩)
      fun _ x m5 a5 _ ⟨hS5, hg5, hf5, ht5, ys, hx, hys⟩ => ?_
    refine ⟨hS5, hg5, fun i hi hio => ?_, by rw [htw] at ht5; have := hg3.iw; have := hg4.iw; omega,
      (2, hs, decI (r3.headD 0)) :: ys, by simp [hx], ?_⟩
    · rw [hf5 i (by rw [htw]; have := hg3.iw; have := hg4.iw; omega)
        (by rw [hd11, hrl1]; omega)]
      have hrlp : 0 < rl.toNat :=
        Nat.pos_of_ne_zero fun e => hrl0 (UInt64.toNat_inj.mp (by simpa using e))
      have hne : ¬ (dst.toNat ≤ i ∧ i < dst.toNat + [r4.headD 0].length) := by
        simp only [List.length_singleton]; rcases hio with h | h <;> omega
      simp only [iwA, aread_apply]
      rw [hgetw i, ite_eq_right hne, hg4.iwGet i (by have := hg3.iw; omega), hg3.iwGet i hi]
    · have hrl' : rl.toNat = (rl - 1).toNat + 1 := by
        have : rl.toNat ≠ 0 := fun e => hrl0 (UInt64.toNat_inj.mp (by simpa using e))
        rw [hrl1]; omega
      rw [hrl']
      refine PtrsL.cons_intro (q := r4.headD 0) ?_ ?_ (by rw [← hd11]; exact hys)
      · rw [hf5 dst.toNat (by rw [htw]; have := hg3.iw; have := hg4.iw; omega) (by omega)]
        simp only [iwA, aread_apply]
        rw [hgetw]; simp
      · refine ⟨2, ho, hln, r3.headD 0, ?_, rfl, ?_, ?_, hl3, rfl⟩
        · refine ⟨by have := hW4.1; rw [htw] at ht5; omega, fun k hk => ?_⟩
          rw [hf5 ((r4.headD 0).toNat + k) (by rw [htw]; have := hW4.1; simp at this hk ⊢; omega)
            (Or.inr (by rw [hd11, hrl1]; rw [hq4']; have := hg3.iw; have := hg4.iw; omega))]
          simp only [iwA, aread_apply]
          rw [hgetw, ite_eq_right (by simp only [List.length_singleton]; rw [hq4']; have := hg3.iw; omega)]
          simpa [iwA] using hW4.2 k hk
        · rw [htw] at ht5; have := hg3.iw; have := hg4.iw; have := hg0.iw; omega
        · rw [decHL_grow hg5 hb1]; exact hd1

/-- **`str_cert_stmts()` refines `strCertStmts`**: the empty list's statement into the first slot
of a fresh slice, then the five range statements (`strCertSteps_ref`) into the rest
(`decPtrs Stmt4At`). -/
@[refines ConRon.Arena.strCertStmts]
theorem strCertStmts_ref (hX : StrStmtsProg p) :
    CallRef p "str_cert_stmts" [] (StageR vis fe) strCertStmts
      (KeepPost vis fe (decPtrs Stmt4At)) := by
  refine CallRef.of_sim (M := fun j mm => strCertStmtsW p (j + 1) mm)
    (fun j s₀ => strCertStmts_specW p hX.lStrCertStmts (j + 1) s₀) fun j m s hS => ?_
  rw [strCertStmtsW.arm1]; unfold strCertStmts
  have hM := hX.toMasterProg
  refine Sim.ntB ((natVar_ref hX.toDmProg2 0).simG hS (.refl m))
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((listU8Ty_ref hX).simG hS1 hg1) fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  refine Sim.ntB ((internFVar_ref hM 1 (r2.headD 0) hl2).simG hS2 hg2)
    fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  refine Sim.ntB ((byteListNil_ref hX.toByteBaseProg).simG hS3 hg3)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  refine Sim.ntB ((utf8Valid_ref hX (r4.headD 0)).simG hS4 hg4)
    fun r5 _ m5 a5 ⟨hS5, hg5, hl5, rfl⟩ => ?_
  refine Sim.ntB ((utf8Valid_ref hX (r3.headD 0)).simG hS5 hg5)
    fun r6 _ m6 a6 ⟨hS6, hg6, hl6, rfl⟩ => ?_
  refine Sim.ntB ((utf8Ranges_ref hX (r1.headD 0)).sim ⟨hS6, hl1⟩)
    fun r7 rs m7 a7 ⟨hS7, hg7', hR7, _, h5⟩ => ?_
  have hg7 := hg6.trans hg7'
  replace hR7 := hR7.imp fun _ _ _ h => RangeAbove.rangeAt h
  rw [h5] at hR7 ⊢
  -- the slice
  refine (iwAlloc_fref p hX.lIwAlloc (1 + 5)).simB hS7.iw fun r8 m8 h8 => ?_
  obtain ⟨hq8, -, hk8, -, ht8⟩ := h8
  have hS8 := hk8.2 _ _ _ hS7
  have hsl : (r8.headD 0).toNat = iwTop m7 := by rw [hq8]; rfl
  have hlt : iwTop m8 < 2 ^ 64 := UInt64.toNat_lt _
  have ht8' : iwTop m8 = iwTop m7 + 6 := ht8
  -- the empty list's statement
  refine (stmt4_fref hX 0 0 0 (r5.headD 0)).simB hS8.iw fun r9 m9 hR9 => ?_
  have hS9 := hR9.2.1.2 _ _ _ hS8
  have hg9 := hR9.2.1.1
  have hq9 : (r9.headD 0).toNat = iwTop m8 := by rw [hR9.1]; rfl
  have hW9 := WordsAt.of_post hR9
  obtain ⟨hSw, hGw, htw, hgetw⟩ := wrIW_above (ws := [r9.headD 0]) (q := r8.headD 0) hS9
    (hk8.1.trans hg9) (by omega) (by have := hg9.iw; simp only [List.length_singleton]; omega)
  have ew : wrIW m9 (r8.headD 0) [r9.headD 0] = m9.set64 IW (r8.headD 0) (r9.headD 0) := rfl
  rw [ew] at hSw hGw htw hgetw
  have hd1 : (r8.headD 0 + 1).toNat = (r8.headD 0).toNat + 1 := L.toNat_add_one_of_lt (by omega)
  -- the range statements
  refine Sim.ntRet ((strCertSteps_ref hX (r3.headD 0) (r6.headD 0) hl3 m7 rs
    [(0, [], decI (r5.headD 0))] (r7.headD 0) 5 (r8.headD 0 + 1)).sim
    ⟨hSw, hGw, hR7, by rw [hd1]; omega, by rw [hd1, htw]; have := hg9.iw; have : (5 : Word).toNat = 5 := rfl; omega⟩)
    fun _ x m10 a10 _ ⟨hS10, hg10, hf10, ht10, ys, hx, hys⟩ => ?_
  refine ⟨hS10, hg7.trans hg10, ?_⟩
  rw [hx]
  simp only [decPtrs, List.headD_cons, List.tail_cons, List.singleton_append]
  have h6 : (1 + 5 : Word).toNat = 5 + 1 := rfl
  rw [h6]
  refine PtrsL.cons_intro (q := r9.headD 0) ?_ ?_ (by rw [← hd1]; exact hys)
  · rw [hf10 _ (by rw [htw]; have := hg9.iw; omega) (by omega)]
    simp only [iwA, aread_apply]
    rw [hgetw]; simp
  · refine ⟨0, 0, 0, r5.headD 0, ⟨by have := hW9.1; simp only [List.length_cons, List.length_nil] at this ⊢; rw [htw] at ht10; omega,
      fun k hk => ?_⟩, rfl, Nat.zero_le _, by simp [decHL, hslice?], hl5, rfl⟩
    have hk4 : k < 4 := by simpa using hk
    rw [hf10 ((r9.headD 0).toNat + k) (by
      rw [htw]; have := hW9.1; simp only [List.length_cons, List.length_nil] at this; omega)
      (Or.inr (by rw [hd1, hq9]; have : (5 : Word).toNat = 5 := rfl; omega))]
    simp only [iwA, aread_apply]
    rw [hgetw, ite_eq_right (by simp only [List.length_singleton]; rw [hq9]; omega)]
    simpa [iwA] using hW9.2 k hk

/-- **`str_cert_applied(proof, vars, ho, hl)` refines `strCertApplied`** for the hypotheses of the
`IW` slice `(ho, hl)`: the proof applied to `fvar 0 : Nat`, `fvar 1 : List UInt8` and one `fvar`
per hypothesis (one or two); a statement of no variables is its proof. -/
@[refines ConRon.Arena.strCertApplied]
theorem strCertApplied_ref (hX : StrStmtsProg p) (proof vars ho hl : Word) (hyps : List EIdx) :
    CallRef p "str_cert_applied" [proof, vars, ho, hl]
      (fun m s => StageR vis fe m s ∧ H proof ∧ decHL m ho.toNat hl.toNat = some hyps ∧
        ho.toNat + hl.toNat ≤ iwTop m)
      (strCertApplied (decE proof) vars.toNat hyps) (KeepPost vis fe decW0E) := by
  refine CallRef.of_sim (M := fun j mm => strCertAppliedW p (j + 1) mm proof vars ho hl)
    (fun j s₀ => strCertApplied_specW p hX.lStrCertApplied (j + 1) s₀ proof vars ho hl)
    fun j m s ⟨hS, hp, hd, hb⟩ => ?_
  have hM := hX.toMasterProg
  by_cases hv : vars = 0
  · rw [strCertAppliedW.arm1 _ _ _ _ _ _ _ hv]
    subst hv
    exact Sim.ret ⟨hS, .refl m, hp, rfl⟩
  rw [strCertAppliedW.arm2 _ _ _ _ _ _ _ hv]
  have hv' : (vars.toNat == 0) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq]
    exact fun e => hv (UInt64.toNat_inj.mp (by rw [e]; rfl))
  unfold strCertApplied
  simp only [hv', Bool.false_eq_true, ↓reduceIte]
  refine Sim.ntB ((natVar_ref hX.toDmProg2 0).simG hS (.refl m))
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((listU8Ty_ref hX).simG hS1 hg1) fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  refine Sim.ntB ((internFVar_ref hM 1 (r2.headD 0) hl2).simG hS2 hg2)
    fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  refine Sim.ntB ((mkApp_ref hM proof (r1.headD 0)).simG hS3 hg3)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  refine Sim.ntB ((mkApp_ref hM (r4.headD 0) (r3.headD 0)).simG hS4 hg4)
    fun r5 _ m5 a5 ⟨hS5, hg5, hl5, rfl⟩ => ?_
  have hlen := decHL_length m hd
  rcases hyps with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, rest⟩⟩⟩
  · have hl0 : hl = 0 := UInt64.toNat_inj.mp (by simp at hlen ⊢; omega)
    subst hl0
    simp only [show (0 : Word) ≠ 1 by decide, show (0 : Word) ≠ 2 by decide, ↓reduceIte]
    exact Sim.ret ⟨hS5, hg5, hl5, rfl⟩
  · have hl1 : hl = 1 := UInt64.toNat_inj.mp (by simp at hlen ⊢; omega)
    obtain ⟨-, hw1, rfl, -⟩ := decHL_cons_iw hS.iw.iwSize hd
    subst hl1
    simp only [↓reduceIte]
    rw [rdW_iw_grow hg5 (by simp at hb; omega)]
    refine Sim.ntB ((internFVar_ref hM 2 (rdW (m.arr64 IW) ho) hw1).simG hS5 hg5)
      fun r6 _ m6 a6 ⟨hS6, hg6, hl6, rfl⟩ => ?_
    exact Sim.ntRet ((mkApp_ref hM (r5.headD 0) (r6.headD 0)).simG hS6 hg6) fun _ _ _ _ _ h => h
  · have hl2' : hl = 2 := UInt64.toNat_inj.mp (by simp at hlen ⊢; omega)
    obtain ⟨-, hw1, rfl, hd'⟩ := decHL_cons_iw hS.iw.iwSize hd
    obtain ⟨-, hw2, rfl, -⟩ := decHL_cons_iw hS.iw.iwSize hd'
    subst hl2'
    simp only [show (2 : Word) ≠ 1 by decide, ↓reduceIte]
    have ho1 : (ho + 1).toNat = ho.toNat + 1 := L.toNat_add_one_of_lt (by
      have : iwTop m < 2 ^ 64 := UInt64.toNat_lt _
      simp at hb; omega)
    rw [rdW_iw_grow hg5 (by simp at hb; omega)]
    refine Sim.ntB ((internFVar_ref hM 2 (rdW (m.arr64 IW) ho) hw1).simG hS5 hg5)
      fun r6 _ m6 a6 ⟨hS6, hg6, hl6, rfl⟩ => ?_
    refine Sim.ntB ((mkApp_ref hM (r5.headD 0) (r6.headD 0)).simG hS6 hg6)
      fun r7 _ m7 a7 ⟨hS7, hg7, hl7, rfl⟩ => ?_
    rw [rdW_iw_grow hg7 (by rw [ho1]; simp at hb; omega)]
    refine Sim.ntB ((internFVar_ref hM 3 (rdW (m.arr64 IW) (ho + 1)) hw2).simG hS7 hg7)
      fun r8 _ m8 a8 ⟨hS8, hg8, hl8, rfl⟩ => ?_
    exact Sim.ntRet ((mkApp_ref hM (r7.headD 0) (r8.headD 0)).simG hS8 hg8) fun _ _ _ _ _ h => h
  · have h1' : hl ≠ 1 := fun e => by subst e; simp at hlen
    have h2' : hl ≠ 2 := fun e => by subst e; simp at hlen
    simp only [h1', h2', ↓reduceIte]
    exact Sim.ret ⟨hS5, hg5, hl5, rfl⟩

end pieces

end L.Ind
