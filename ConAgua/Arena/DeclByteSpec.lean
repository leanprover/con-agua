module

public import ConAgua.Arena.DeclByteEqs
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import Std.WP.Triple.SpecLemmas
import all ConAgua.Arena.DeclArmsByte
import all ConAgua.Arena.LitProj

@[expose] public section

/-!
# The byte array operations' guards under `StageR` (lane `ronsync17`, helper `ronsync17-byte`)

`arrow_consts` (core's, `LitProj.lean`) and `byte_op_ty`, the pinned types, as builders at the
stage relation.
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
    CallRef p "arrow_consts" [a, b] (fun m s => StageR vis fe m s ∧ H a ∧ H b)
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
    CallRef p "byte_op_ty" [c] (fun m s => StageR vis fe m s ∧ H c) (byteOpTy (decI c))
      (KeepPost vis fe decW0E) := by
  refine CallRef.of_sim (M := fun k mm => byteOpTyW p (k + 1) mm c)
    (fun k s₀ => byteOpTy_specW p hN.lByteOpTy (k + 1) s₀ c) fun k m s ⟨hS, hc⟩ => ?_
  rw [byteOpTyW.arm1]; unfold byteOpTy
  have hM := hN.toMasterProg
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 64 pinByteArraySize rfl).sim hS)
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 65 pinByteArrayGetAsNat rfl).sim hS1)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 54 pinByteArray rfl).sim hS2)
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
  · refine Sim.ntB ((pinSlot_ref p hM.lPinAt 59 pinUInt8 rfl).sim hS4)
      fun r5 _ m5 a5 ⟨hS5, hg5, hl5, rfl⟩ => ?_
    exact Sim.ntRet ((arrowConsts_ref hN (r4.headD 0) (r5.headD 0)).sim ⟨hS5, hl4, hl5⟩)
      fun _ _ _ _ _ ⟨h1, h2, h3, h4⟩ => ⟨h1, g4.trans (hg5.trans h2), h3, h4⟩

end spec

end L.Ind
