module

public import ConAgua.Arena.DeclByteEqs
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import Std.WP.Triple.SpecLemmas
import ConAgua.Arena.Verdict
import ConAgua.Arena.DeclNatGate
import all ConAgua.Arena.DeclArmsByte
import all ConAgua.Arena.LitProj

@[expose] public section

/-!
# The byte array operations' guards under `StageR` (lane `ronsync17`, helper `ronsync17-byte`)

`arrow_consts` (core's, `LitProj.lean`) and `byte_op_ty`, the pinned types, as builders at the
stage relation; `defn_lp_free_ty_is` (core's, a pure read of `env_find`'s record) and
`byte_op_stored_ok`, the operation stored at its pinned type.
-/

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena

section spec
variable {vis : Word} {fe : IFEnv} {p : Prog}

/-- The lookups of the guards' functions. -/
structure ByteSpecProg (p : Prog) : Prop extends ByteEqProg p where
  lArrowConsts : p.lookup "arrow_consts" = some arrowConstsL
  lByteOpTy : p.lookup "byte_op_ty" = some byteOpTyL

/-- **`arrow_consts` is its model `arrowConstsW`** (generated). -/
l_model arrowConsts_specW (p : Prog) (hp : p.lookup "arrow_consts" = some arrowConstsL)
  fns [hp ↦ arrowConstsW list]
  specs [callW_spec p n "const_e", callW_spec p n "mk_forall"]
  grind [arena_grind] bind ntBW

@[refines ConRon.Arena.arrowConsts]
theorem arrowConsts_ref (hN : ByteSpecProg p) (a b : Word) :
    CallRef p "arrow_consts" [a, b] (fun m s => StageR vis fe m s ∧ HW a ∧ HW b)
      (arrowConsts (decI a) (decI b)) (KeepPost vis fe decW0E) := by
  refine CallRef.of_sim (M := fun k mm => arrowConstsW p (k + 1) mm a b)
    (fun k s₀ => arrowConsts_specW p hN.lArrowConsts (k + 1) s₀ a b) fun k m s ⟨hS, ha, hb⟩ => ?_
  rw [arrowConstsW.arm1]; unfold arrowConsts
  have hM := hN.toMasterProg
  refine Sim.ntB ((constE_ref hM a).sim ⟨hS, ha⟩) fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((constE_ref hM b).sim ⟨hS1, hb⟩) fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  exact Sim.ntRet ((mkForall_ref hM (r1.headD 0) (r2.headD 0)).sim hS2)
    fun _ _ _ _ _ ⟨hS3, hg3, hl3, hx3⟩ => ⟨hS3, hg1.trans (hg2.trans hg3), hl3, hx3⟩

/-- **`byte_op_ty` is its model `byteOpTyW`** (generated). -/
l_model byteOpTy_specW (p : Prog) (hp : p.lookup "byte_op_ty" = some byteOpTyL)
  fns [hp ↦ byteOpTyW list]
  specs [callW_spec p n "pin_at", callW_spec p n "arrow_consts", callW_spec p n "const_e",
    callW_spec p n "mk_forall"]
  grind [arena_grind] bind ntBW

/-- **`byte_op_ty` refines `byteOpTy`**: the pins, then the three-way choice on the name. -/
@[refines ConRon.Arena.byteOpTy]
theorem byteOpTy_ref (hN : ByteSpecProg p) (c : Word) :
    CallRef p "byte_op_ty" [c] (fun m s => StageR vis fe m s ∧ HW c) (byteOpTy (decI c))
      (KeepPost vis fe decW0E) := by
  refine CallRef.of_sim (M := fun k mm => byteOpTyW p (k + 1) mm c)
    (fun k s₀ => byteOpTy_specW p hN.lByteOpTy (k + 1) s₀ c) fun k m s ⟨hS, hc⟩ => ?_
  rw [byteOpTyW.arm1]; unfold byteOpTy
  have hM := hN.toMasterProg
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 61 pinByteArraySize rfl).sim hS)
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 62 pinByteArrayGetAsNat rfl).sim hS1)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 51 pinByteArray rfl).sim hS2)
    fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 1 pinNat rfl).sim hS3)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  have g4 : IWGrow m m4 := hg1.trans (hg2.trans (hg3.trans hg4))
  refine Sim.iteH hc hl1 (fun _ => Sim.ntRet ((arrowConsts_ref hN (r3.headD 0) (r4.headD 0)).sim
    ⟨hS4, hl3, hl4⟩) fun _ _ _ _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1, g4.trans h2, h3, h4⟩) fun _ => ?_
  refine Sim.iteH hc hl2 (fun _ => ?_) fun _ => ?_
  · refine Sim.ntB ((constE_ref hM (r3.headD 0)).sim ⟨hS4, hl3⟩)
      fun r5 _ m5 a5 ⟨hS5, hg5, hl5, rfl⟩ => ?_
    refine Sim.ntB ((arrowConsts_ref hN (r4.headD 0) (r4.headD 0)).sim ⟨hS5, hl4, hl4⟩)
      fun r6 _ m6 a6 ⟨hS6, hg6, hl6, rfl⟩ => ?_
    exact Sim.ntRet ((mkForall_ref hM (r5.headD 0) (r6.headD 0)).sim hS6)
      fun _ _ _ _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1, g4.trans (hg5.trans (hg6.trans h2)), h3, h4⟩
  · refine Sim.ntB ((pinSlot_ref p hM.lPinAt 56 pinUInt8 rfl).sim hS4)
      fun r5 _ m5 a5 ⟨hS5, hg5, hl5, rfl⟩ => ?_
    exact Sim.ntRet ((arrowConsts_ref hN (r4.headD 0) (r5.headD 0)).sim ⟨hS5, hl4, hl5⟩)
      fun _ _ _ _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1, g4.trans (hg5.trans h2), h3, h4⟩

end spec

/-- The lookups of `byte_op_stored_ok`'s proof. -/
structure ByteStoredProg (p : Prog) : Prop extends ByteSpecProg p where
  lDefnLpFreeTyIs : p.lookup "defn_lp_free_ty_is" = some defnLpFreeTyIsL
  lByteOpStoredOk : p.lookup "byte_op_stored_ok" = some byteOpStoredOkL

/-- **`defn_lp_free_ty_is` is its model `defnLpFreeTyIsW`** (generated). -/
l_model defnLpFreeTyIs_specW (p : Prog) (hp : p.lookup "defn_lp_free_ty_is" = some defnLpFreeTyIsL)
  fns [hp ↦ defnLpFreeTyIsW ro]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  simp []

/-- **`defn_lp_free_ty_is` on `env_find`'s result is `defnLpFreeTyIs` of the found constant.** -/
theorem defnLpFreeTyIs_call {p : Prog} (hp : p.lookup "defn_lp_free_ty_is" = some defnLpFreeTyIsL)
    {k : Nat} {m m' : Mem} {rf r : List Word} {t : Word} {ci : Option IConstantInfo}
    (hfd : decFd m rf ci) (ht : HW t)
    (h : callW p k "defn_lp_free_ty_is" [rf.headD 0, rf.tail.headD 0, t] m = some (r, m')) :
    m' = m ∧ decW0B m r (defnLpFreeTyIs ci (decI t)) := by
  obtain ⟨s', rfl, -, hm, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (defnLpFreeTyIs_specW p hp k _ _ _ _) h
  refine ⟨hm, ?_⟩
  simp only [defnLpFreeTyIsW, erRd_foldN] at hW
  unfold decW0B
  generalize r.headD 0 = w at hW ⊢
  cases ci with
  | none =>
    have hz : rf.headD 0 = 0 := hfd
    simp only [hz, ↓reduceIte, Option.some.injEq] at hW
    subst hW
    simp [defnLpFreeTyIs]
  | some ci =>
  obtain ⟨hf1, hci⟩ := hfd
  simp only [hf1] at hW
  simp only [show (1 : Word) ≠ 0 by decide, ↓reduceIte] at hW
  generalize rf.tail.headD 0 = q at hci hW
  rcases decCI_defn_cases hci with ⟨cv, v, hint, rfl, hk, hcv⟩ | ⟨w, hw, hne, hnd⟩
  · have hk1 : erRd m q = 1 := (erRd_of_erecP hk).1
    obtain ⟨wt, hiff, hwt, hlt, hty, -⟩ := natCvWords hcv
    simp only [hk1, ne_eq, not_true_eq_false, ↓reduceIte, hwt] at hW
    by_cases hl : erRd m (q + (CI.cv + CV.lpsLen)) = 0
    · simp only [hl, not_true_eq_false, ↓reduceIte, Option.some.injEq] at hW
      subst hW
      have hE : cv.levelParams.isEmpty = true := hiff.mp hl
      simp only [defnLpFreeTyIs, hE, Bool.true_and, hty, decI_beq wt t hlt ht]
      by_cases hwt' : wt = t <;> simp [hwt']
    · simp only [hl, not_false_eq_true, ↓reduceIte, Option.some.injEq] at hW
      subst hW
      have hE : cv.levelParams.isEmpty = false := by
        cases h' : cv.levelParams.isEmpty
        · rfl
        · exact absurd (hiff.mpr h') hl
      simp [defnLpFreeTyIs, hE]
  · have hk1 : erRd m q ≠ 1 := by rw [(erRd_of_erecP hw).1]; exact hne
    simp only [hk1, ne_eq, not_false_eq_true, ↓reduceIte, Option.some.injEq] at hW
    subst hW
    have hf : defnLpFreeTyIs (some ci) (decI t) = false := by
      cases ci with
      | defnInfo cv v hint => exact absurd rfl (hnd cv v hint)
      | _ => rfl
    simp [hf]

/-- **`byte_op_stored_ok` is its model `byteOpStoredOkW`** (generated). -/
l_model byteOpStoredOk_specW (p : Prog) (hp : p.lookup "byte_op_stored_ok" = some byteOpStoredOkL)
  fns [hp ↦ byteOpStoredOkW list]
  specs [callW_spec p n "byte_op_ty", callW_spec p n "env_find", callW_spec p n "defn_lp_free_ty_is"]
  grind [arena_grind] bind ntBW

/-- **`byte_op_stored_ok` refines `byteOpStoredOk`**: the pinned type (`byteOpTy_ref`), the
lookup, then `defn_lp_free_ty_is` on its result (`defnLpFreeTyIs_call`). -/
@[refines ConRon.Arena.byteOpStoredOk]
theorem byteOpStoredOk_ref {vis : Word} {fe : IFEnv} {p : Prog} (hN : ByteStoredProg p) (c : Word) :
    CallRef p "byte_op_stored_ok" [vis, c] (fun m a => StageR vis fe m a ∧ HW c)
      (byteOpStoredOk fe (decI c)) (KeepPost vis fe decW0B) := by
  refine CallRef.of_sim (M := fun k mm => byteOpStoredOkW p (k + 1) mm vis c)
    (fun k s₀ => byteOpStoredOk_specW p hN.lByteOpStoredOk (k + 1) s₀ vis c)
    fun k m a ⟨hS, hc⟩ => ?_
  rw [byteOpStoredOkW.arm1]; unfold byteOpStoredOk
  refine Sim.ntB ((byteOpTy_ref hN.toByteSpecProg c).sim ⟨hS, hc⟩)
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, hx1⟩ => ?_
  intro r m' e
  cases h2 : callW p k "env_find" [c, vis] m1 with
  | none => rw [h2] at e; cases e
  | some q2 =>
  obtain ⟨r2, m2⟩ := q2
  rw [h2, bW_some] at e
  obtain ⟨rfl, hfd⟩ := envFind_call hN.toMasterProg c hc hS1.check.env h2
  cases h3 : callW p k "defn_lp_free_ty_is" [r2.headD 0, r2.tail.headD 0, r1.headD 0] m2 with
  | none => rw [h3] at e; cases e
  | some q3 =>
  obtain ⟨r3, m3⟩ := q3
  rw [h3, bW_some, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨rfl, hd⟩ := defnLpFreeTyIs_call hN.lDefnLpFreeTyIs hfd hl1 h3
  refine ⟨_, a1, rfl, hS1, hg1, ?_⟩
  rw [← hx1]; simpa [decW0B] using hd


end L.Ind
