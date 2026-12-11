module

public import ConAgua.Arena.DeclStrStmts
public import ConAgua.Arena.DeclDivModSpec.PureRun
import ConAgua.Arena.DeclByteEqs
import ConAgua.Arena.DeclDivModSpec.Cons
import ConAgua.Arena.DeclDivModSpec.CertTwoEqs
import ConAgua.Arena.IndCopy2
import ConAgua.Arena.IndInstallSpec.DomsW
import ConAgua.Arena.LitProjOfList
import ConAgua.Arena.DeclNatGate
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import ConAgua.Census.Attr
import all ConAgua.Arena.DeclArmsStr

@[expose] public section

/-!
# The `String.ofList`/`Char.ofNat` certificates' statements under `StageR` (lane `ronsync17`,
helper `ronsync17-oflist2`)

The builders of `DeclArmsStr.lean` ("The old string-literal rule's certificates"), each a
`CallRef` of its twin (con-ron's `DeclCheck.lean`, task #662), in the pattern of `DeclStrStmts.lean`:
the straight-line builders by `Sim.ntB` chains over their callees' refinements; the statements as
`StmtL` slices of `rec3` records `[hyps.off, hyps.len, concl]` (`DeclDivModSpec/PureRun.lean`).
The gate past the reads (`DeclOfListAt.lean`) reads `ofListBytesEq_ref` and
`ofListCertStmtsAt_ref`.
-/

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena

/-- The lookups of the statements' builders. -/
structure OfListStmtsProg (p : Prog) : Prop extends StrStmtsProg p where
  lOfBA : p.lookup "of_ba" = some ofBAL
  lEqStr : p.lookup "eq_str" = some eqStrL
  lOfListCtxRest : p.lookup "of_list_ctx_rest" = some ofListCtxRest
  lOfListCtx : p.lookup "of_list_ctx" = some ofListCtxL
  lOfListStepTys : p.lookup "of_list_step_tys" = some ofListStepTys
  lOfListStep : p.lookup "of_list_step" = some ofListStepL
  lOfListStepsGo : p.lookup "of_list_steps_go" = some ofListStepsGoL
  lOfListSteps : p.lookup "of_list_steps" = some ofListStepsL
  lOfListCertStmts : p.lookup "of_list_cert_stmts" = some ofListCertStmtsL
  lCharOfNatCertStmts : p.lookup "char_of_nat_cert_stmts" = some charOfNatCertStmtsL
  lOfListCertStmtsAt : p.lookup "of_list_cert_stmts_at" = some ofListCertStmtsAtL
  lOfListBytesEq : p.lookup "of_list_bytes_eq" = some ofListBytesEqL
  lListCharTy : p.lookup "list_char_ty" = some listCharTyL

/-- A pair of handle words `(r[0], r[1])`. -/
def decW2E (_m : Mem) (r : List Word) (x : EIdx × EIdx) : Prop :=
  H (r.headD 0) ∧ H (r.tail.headD 0) ∧ decI (r.headD 0) = x.1 ∧ decI (r.tail.headD 0) = x.2


/-! ## The models (generated) -/

l_model ofBA_specW (p : Prog) (hp : p.lookup "of_ba" = some ofBAL)
  fns [hp ↦ ofBAW list]
  specs [callW_spec p n "pin_at", callW_spec p n "byte_array_of_list", callW_spec p n "nat_ap2"]
  grind [arena_grind] bind ntBW

l_model eqStr_specW (p : Prog) (hp : p.lookup "eq_str" = some eqStrL)
  fns [hp ↦ eqStrW list]
  specs [callW_spec p n "pin_at", callW_spec p n "const_e", callW_spec p n "eq_at1"]
  grind [arena_grind] bind ntBW

l_model ofListBytesEq_specW (p : Prog) (hp : p.lookup "of_list_bytes_eq" = some ofListBytesEqL)
  fns [hp ↦ ofListBytesEqW list]
  specs [callW_spec p n "list_char_ty", callW_spec p n "intern_fvar", callW_spec p n "mk_app",
    callW_spec p n "pin_at", callW_spec p n "mk_proj", callW_spec p n "nat_ap1"]
  grind [arena_grind] bind ntBW

l_model ofListCtxRest_specW (p : Prog) (hp : p.lookup "of_list_ctx_rest" = some ofListCtxRest)
  fns [hp ↦ ofListCtxRestW list]
  specs [callW_spec p n "intern_fvar", callW_spec p n "mk_app", callW_spec p n "of_ba",
    callW_spec p n "eq_str"]
  grind [arena_grind] extra [ld64_rdW_specE] bind ntBW

l_model ofListCtx_specW (p : Prog) (hp : p.lookup "of_list_ctx" = some ofListCtxL)
  fns [hp ↦ ofListCtxW list]
  specs [callW_spec p n "pin_at", callW_spec p n "const_e", callW_spec p n "intern_fvar",
    callW_spec p n "char_code", callW_spec p n "list_char_ty", callW_spec p n "list_u8_ty",
    callW_spec p n "cert_utf8_valid", callW_spec p n "iw_alloc", callW_spec p n "of_list_ctx_rest"]
  grind [arena_grind] extra [ld64_rdW_specE] bind ntBW

l_model ofListStepTys_specW (p : Prog) (hp : p.lookup "of_list_step_tys" = some ofListStepTys)
  fns [hp ↦ ofListStepTysW list]
  specs [callW_spec p n "iw_alloc"]
  grind [arena_grind] extra [ld64_rdW_specE] bind ntBW

l_model ofListStep_specW (p : Prog) (hp : p.lookup "of_list_step" = some ofListStepL)
  fns [hp ↦ ofListStepW list]
  specs [callW_spec p n "bytes_onto", callW_spec p n "cert_utf8_valid", callW_spec p n "intern_fvar",
    callW_spec p n "of_ba", callW_spec p n "pin_at", callW_spec p n "const_e_zero",
    callW_spec p n "mk_app", callW_spec p n "eq_str", callW_spec p n "of_list_step_tys",
    callW_spec p n "rec3"]
  grind [arena_grind] extra [ld64_rdW_specE] bind ntBW

l_model ofListStepsGo_specW (p : Prog) (hp : p.lookup "of_list_steps_go" = some ofListStepsGoL)
  fns [hp ↦ ofListStepsGoW list]
  specs [callW_spec p n "of_list_step", callW_spec p n "of_list_steps_go"]
  grind [arena_grind] extra [ld64_rdW_specE] bind ntBW

l_model ofListSteps_specW (p : Prog) (hp : p.lookup "of_list_steps" = some ofListStepsL)
  fns [hp ↦ ofListStepsW list]
  specs [callW_spec p n "utf8_ranges", callW_spec p n "of_list_steps_go"]
  grind [arena_grind] extra [ld64_rdW_specE] bind ntBW

l_model ofListCertStmts_specW (p : Prog) (hp : p.lookup "of_list_cert_stmts" = some ofListCertStmtsL)
  fns [hp ↦ ofListCertStmtsW list]
  specs [callW_spec p n "of_list_ctx", callW_spec p n "byte_list_nil", callW_spec p n "cert_utf8_valid",
    callW_spec p n "intern_fvar", callW_spec p n "of_ba", callW_spec p n "pin_at",
    callW_spec p n "const_e_zero", callW_spec p n "mk_app", callW_spec p n "eq_str",
    callW_spec p n "sl_new1", callW_spec p n "rec3", callW_spec p n "iw_alloc",
    callW_spec p n "of_list_steps"]
  grind [arena_grind] extra [ld64_rdW_specE] bind ntBW

l_model charOfNatCertStmts_specW (p : Prog)
  (hp : p.lookup "char_of_nat_cert_stmts" = some charOfNatCertStmtsL)
  fns [hp ↦ charOfNatCertStmtsW list]
  specs [callW_spec p n "pin_at", callW_spec p n "const_e", callW_spec p n "intern_fvar",
    callW_spec p n "mk_app", callW_spec p n "char_code", callW_spec p n "eq_at1",
    callW_spec p n "utf8_leq", callW_spec p n "utf8_geq", callW_spec p n "iw_alloc",
    callW_spec p n "rec3"]
  grind [arena_grind] extra [ld64_rdW_specE] bind ntBW

l_model ofListCertStmtsAt_specW (p : Prog)
  (hp : p.lookup "of_list_cert_stmts_at" = some ofListCertStmtsAtL)
  fns [hp ↦ ofListCertStmtsAtW list]
  specs [callW_spec p n "pin_at", callW_spec p n "of_list_cert_stmts",
    callW_spec p n "char_of_nat_cert_stmts"]
  grind [arena_grind] bind ntBW

section stmts
variable {vis : Word} {fe : IFEnv} {p : Prog}

/-- **`list_char_ty()` refines `listCharTy`** at the stage relation: `List.{0} Char`. -/
@[refines ConRon.Arena.listCharTy]
theorem listCharTy_ref (hX : OfListStmtsProg p) :
    CallRef p "list_char_ty" [] (StageR vis fe) listCharTy (KeepPost vis fe decW0E) := by
  intro n m a r m' hS h
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', hs', -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (listCharTy_spec p hX.lListCharTy n _) h
  have hM := hX.toMasterProg
  have hsim : Sim (lctW p n m) listCharTy a
      (fun w x m' a' => StageR vis fe m' a' ∧ IWGrow m m' ∧ H w ∧ decI w = x) := by
    unfold lctW listCharTy
    refine Sim.ntB ((pinSlot_ref p hM.lPinAt 7 pinList rfl).simG hS (.refl m))
      fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
    refine Sim.ntB ((constEZero_ref hX.toByteBaseProg (r1.headD 0)).simG ⟨hS1, hl1⟩ hg1)
      fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
    refine Sim.ntB ((pinSlot_ref p hM.lPinAt 10 pinChar rfl).simG hS2 hg2)
      fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
    refine Sim.ntB ((constE_ref hM (r3.headD 0)).simG ⟨hS3, hl3⟩ hg3)
      fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
    exact Sim.ntRet ((mkApp_ref hM (r2.headD 0) (r4.headD 0)).simG hS4 hg4) fun _ _ _ _ _ h => h
  obtain ⟨x, a', hr, hS', hg', hw, hx⟩ := hsim _ _ hW
  subst hs'
  exact ⟨x, a', hr, hS', hg', hw, hx⟩

/-- **`of_ba(bs, h)` refines `ofBA`**: `String.ofByteArray ⟨⟨bs⟩⟩ h`. -/
@[refines ConRon.Arena.ofBA]
theorem ofBA_ref (hX : OfListStmtsProg p) (bs h : Word) :
    CallRef p "of_ba" [bs, h] (fun m s => StageR vis fe m s ∧ H h) (ofBA (decE bs) (decE h))
      (KeepPost vis fe decW0E) := by
  refine CallRef.of_sim (M := fun j mm => ofBAW p (j + 1) mm bs h)
    (fun j s₀ => ofBA_specW p hX.lOfBA (j + 1) s₀ bs h) fun j m s ⟨hS, hh⟩ => ?_
  rw [ofBAW.arm1]; unfold ofBA
  refine Sim.ntB ((pinSlot_ref p hX.lPinAt 52 pinStringOfByteArray rfl).simG hS (.refl m))
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((byteArrayOfList_ref hX.toByteBaseProg bs).simG hS1 hg1)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  exact Sim.ntRet ((natAp2_ref hX.toNatEqProg (r1.headD 0) (r2.headD 0) h).simG
    ⟨hS2, hl1, hl2, hh⟩ hg2) fun _ _ _ _ _ h => h

/-- **`eq_str(a, b)` refines `eqStr`**: `Eq.{1} String a b`. -/
@[refines ConRon.Arena.eqStr]
theorem eqStr_ref (hX : OfListStmtsProg p) (x y : Word) :
    CallRef p "eq_str" [x, y] (StageR vis fe) (eqStr (decE x) (decE y)) (KeepPost vis fe decW0E) := by
  refine CallRef.of_sim (M := fun j mm => eqStrW p (j + 1) mm x y)
    (fun j s₀ => eqStr_specW p hX.lEqStr (j + 1) s₀ x y) fun j m s hS => ?_
  rw [eqStrW.arm1]; unfold eqStr
  refine Sim.ntB ((pinSlot_ref p hX.lPinAt 5 pinString rfl).simG hS (.refl m))
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((constE_ref hX.toMasterProg (r1.headD 0)).simG ⟨hS1, hl1⟩ hg1)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  exact Sim.ntRet ((eqAt1_ref hX.toDmProg2 (r2.headD 0) x y).simG hS2 hg2) fun _ _ _ _ _ h => h

/-- **`of_list_bytes_eq(v)` refines `ofListBytesEq`**: the two sides of `String.ofList`'s bytes'
comparison. -/
@[refines ConRon.Arena.ofListBytesEq]
theorem ofListBytesEq_ref (hX : OfListStmtsProg p) (v : Word) :
    CallRef p "of_list_bytes_eq" [v] (fun m s => StageR vis fe m s ∧ H v)
      (ofListBytesEq (decE v)) (KeepPost vis fe decW2E) := by
  refine CallRef.of_sim (M := fun j mm => ofListBytesEqW p (j + 1) mm v)
    (fun j s₀ => ofListBytesEq_specW p hX.lOfListBytesEq (j + 1) s₀ v) fun j m s ⟨hS, hv⟩ => ?_
  rw [ofListBytesEqW.arm1]; unfold ofListBytesEq
  have hM := hX.toMasterProg
  refine Sim.ntB ((listCharTy_ref hX).simG hS (.refl m)) fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((internFVar_ref hM 0 (r1.headD 0) hl1).simG hS1 hg1)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  refine Sim.ntB ((mkApp_ref hM v (r2.headD 0)).simG hS2 hg2)
    fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 5 pinString rfl).simG hS3 hg3)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  refine Sim.ntB ((mkProj_ref hM (r4.headD 0) 0 (r3.headD 0)).simG hS4 hg4)
    fun r5 _ m5 a5 ⟨hS5, hg5, hl5, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 53 pinListUtf8Encode rfl).simG hS5 hg5)
    fun r6 _ m6 a6 ⟨hS6, hg6, hl6, rfl⟩ => ?_
  refine Sim.ntB ((natAp1_ref hX.toNatEqProg (r6.headD 0) (r2.headD 0)).simG ⟨hS6, hl6, hl2⟩ hg6)
    fun r7 _ m7 a7 ⟨hS7, hg7, hl7, rfl⟩ => ?_
  exact Sim.ret ⟨hS7, hg7, hl5, hl7, rfl, rfl⟩

/-- **`char_of_nat_cert_stmts(ofn)` refines `charOfNatCertStmts`**: the two statements' binder
types in one 5-word record, their `rec3` records in a fresh 2-slot slice (`decStmtL`). -/
@[refines ConRon.Arena.charOfNatCertStmts]
theorem charOfNatCertStmts_ref (hX : OfListStmtsProg p) (ofn : Word) :
    CallRef p "char_of_nat_cert_stmts" [ofn] (StageR vis fe) (charOfNatCertStmts (decE ofn))
      (KeepPost vis fe decStmtL) := by
  refine CallRef.of_sim (M := fun j mm => charOfNatCertStmtsW p (j + 1) mm ofn)
    (fun j s₀ => charOfNatCertStmts_specW p hX.lCharOfNatCertStmts (j + 1) s₀ ofn)
    fun j m s hS => ?_
  rw [charOfNatCertStmtsW.arm1]; unfold charOfNatCertStmts
  have hM := hX.toMasterProg
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 1 pinNat rfl).simG hS (.refl m))
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((constE_ref hM (r1.headD 0)).simG ⟨hS1, hl1⟩ hg1)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  refine Sim.ntB ((internFVar_ref hM 0 (r2.headD 0) hl2).simG hS2 hg2)
    fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  refine Sim.ntB ((mkApp_ref hM ofn (r3.headD 0)).simG hS3 hg3)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  refine Sim.ntB ((charCode_ref hX.toByteBaseProg (r4.headD 0)).simG hS4 hg4)
    fun r5 _ m5 a5 ⟨hS5, hg5, hl5, rfl⟩ => ?_
  refine Sim.ntB ((eqAt1_ref hX.toDmProg2 (r2.headD 0) (r5.headD 0) (r3.headD 0)).simG hS5 hg5)
    fun r6 _ m6 a6 ⟨hS6, hg6, hl6, rfl⟩ => ?_
  refine Sim.ntB ((utf8Leq_ref hX.toStrStmtsProg (r3.headD 0) 55295).simG ⟨hS6, hl3⟩ hg6)
    fun r7 _ m7 a7 ⟨hS7, hg7, hl7, rfl⟩ => ?_
  refine Sim.ntB ((utf8Geq_ref hX.toStrStmtsProg (r3.headD 0) 57344).simG ⟨hS7, hl3⟩ hg7)
    fun r8 _ m8 a8 ⟨hS8, hg8, hl8, rfl⟩ => ?_
  refine Sim.ntB ((utf8Leq_ref hX.toStrStmtsProg (r3.headD 0) 1114111).simG ⟨hS8, hl3⟩ hg8)
    fun r9 _ m9 a9 ⟨hS9, hg9, hl9, rfl⟩ => ?_
  -- the binder types' record
  refine (iwAlloc_fref p hX.lIwAlloc 5).simB hS9.iw fun r10 m10 h10 => ?_
  have hR10 := recPost_alloc (ws := [r2.headD 0, r7.headD 0, r2.headD 0, r8.headD 0, r9.headD 0])
    rfl hS9.iw h10
  have e10 : ((((m10.set64 IW (r10.headD 0) (r2.headD 0)).set64 IW (r10.headD 0 + 1)
      (r7.headD 0)).set64 IW (r10.headD 0 + 2) (r2.headD 0)).set64 IW (r10.headD 0 + 3)
      (r8.headD 0)).set64 IW (r10.headD 0 + 4) (r9.headD 0) =
      wrIW m10 (r10.headD 0) [r2.headD 0, r7.headD 0, r2.headD 0, r8.headD 0, r9.headD 0] := by
    simp only [wrIW, UInt64.add_assoc, UInt64.reduceAdd]
  rw [e10]
  have hS10 := hR10.2.1.2 _ _ _ hS9
  have hg10 := hR10.2.1.1
  have hA := WordsAt.of_post hR10
  have hH := allH_cons hl2 (allH_cons hl7 (allH_cons hl2 (allH_cons hl8 (allH_cons hl9 allH_nil))))
  have hq : (r10.headD 0).toNat = iwTop m9 := by rw [h10.1]; rfl
  have htop10 := hR10.2.2.2.1
  simp only [List.length_cons, List.length_nil] at htop10
  have hlt : iwTop (wrIW m10 (r10.headD 0)
      [r2.headD 0, r7.headD 0, r2.headD 0, r8.headD 0, r9.headD 0]) < 2 ^ 64 := UInt64.toNat_lt _
  have hq2 : (r10.headD 0 + 2).toNat = (r10.headD 0).toNat + 2 := L.toNat_add_of_lt _ _ (by
    rw [show (2 : Word).toNat = 2 from rfl]; omega)
  have hd1 := hA.dec (κ := .expr) hH 0 2 (by simp)
  have hd2 := hA.dec (κ := .expr) hH 2 3 (by simp)
  simp only [Nat.add_zero, List.drop_zero, List.drop_succ_cons, List.take_succ_cons,
    List.take_zero, List.map_cons, List.map_nil] at hd1 hd2
  -- the two statements
  refine (rec3_fref p hX.lIwAlloc hX.lRec3 (r10.headD 0) 2 (r6.headD 0)).simB hS10.iw
    fun r11 m11 hR11 => ?_
  have hst1 := stmtAt_of_rec3 hR11 hS10.iw (by rw [hq]; simp only [show (2 : Word).toNat = 2 from rfl]; omega)
    (by rw [show (2 : Word).toNat = 2 from rfl]; exact hd1) hl6
  have hS11 := hR11.2.1.stage hS10
  have hg11 := hR11.2.1.1
  refine (rec3_fref p hX.lIwAlloc hX.lRec3 (r10.headD 0 + 2) 3 (r6.headD 0)).simB hS11.iw
    fun r12 m12 hR12 => ?_
  have hst2 := stmtAt_of_rec3 hR12 hS11.iw
    (by rw [hq2, show (3 : Word).toNat = 3 from rfl]; have := hg11.iw; omega)
    (by rw [hq2, show (3 : Word).toNat = 3 from rfl, decHL_grow hg11 (by omega)]; exact hd2) hl6
  have hS12 := hR12.2.1.stage hS11
  have hg12 := hR12.2.1.1
  -- the slice of the two records
  refine (iwAlloc_fref p hX.lIwAlloc 2).simB hS12.iw fun r13 m13 h13 => ?_
  have hR13 := recPost_alloc (ws := [r11.headD 0, r12.headD 0]) rfl hS12.iw h13
  have e13 : (m13.set64 IW (r13.headD 0) (r11.headD 0)).set64 IW (r13.headD 0 + 1) (r12.headD 0) =
      wrIW m13 (r13.headD 0) [r11.headD 0, r12.headD 0] := by
    simp only [wrIW]
  rw [e13]
  exact Sim.ret ⟨hR13.2.1.2 _ _ _ hS12, hg9.trans (hg10.trans (hg11.trans (hg12.trans
    hR13.2.1.1))), stmtL_of_rec2 hR13 (hst1.grow hg12) hst2⟩

/-- **`of_list_cert_stmts_at(c, v)` refines `ofListCertStmtsAt`**: the statements at the
definition of `c`, a `StmtL` slice (`decStmtL`). -/
@[refines ConRon.Arena.ofListCertStmtsAt]
theorem ofListCertStmtsAt_ref (hX : OfListStmtsProg p) (c v : Word) :
    CallRef p "of_list_cert_stmts_at" [c, v] (fun m s => StageR vis fe m s ∧ H c ∧ H v)
      (ofListCertStmtsAt (decI c) (decE v)) (KeepPost vis fe decStmtL) := by
  sorry

end stmts

end L.Ind
