module

public import ConAgua.Arena.DeclNatBase
public import ConAgua.Arena.StrLs1
public import ConAgua.Arena.LitProj
public import ConAgua.Arena.DeclArmsByte
public import ConAgua.Arena.RomExpr
import ConAgua.Arena.IndRealNames
import ConAgua.Arena.DerRel
import ConAgua.Arena.NatArms
import ConAgua.Arena.InstLPRef
import ConAgua.Arena.IndLibSpec
import ConAgua.Arena.ArenaRel
import ConAgua.Arena.ConsLibRel
import ConAgua.Arena.LsStore
import ConAgua.Front.ApplyExprRefine
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import Std.WP.Triple.SpecLemmas
import all ConAgua.Arena.LitProj
import all ConAgua.Arena.DeclArmsByte

@[expose] public section

/-!
# The byte array operations' builders under `StageR` (lane `ronsync17`, helper `ronsync17-byte`)

`str_ls1` and `const_e_zero` (core's `.const n [.zero]`, `LitProj.lean`) at the stage relation,
then the straight-line builders of `DeclArmsByte.lean`: `byte_array_of_list`, `byte_list_cons`,
`byte_list_nil`, `byte_nat` and `char_code`, each a `CallRef` of its twin (con-ron's `Core.lean`,
"The certified byte array operations").

`str_ls1` pushes its handle at the pool top and interns the one-word slice there (`intern_ls`):
the pool grows (`Grows.push1t`), the level-list store takes the new list (`internLs_D`), and the
stage relation survives the pool's growth and the store's write (`StageR.of_walkM`), as
`intern_ls_iw` does from an `IW` slice (`ilF_ok`).
-/

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena

/-- The lookups the builders' proofs need: master's interners, `str_ls1` and the level-list
store's `intern_ls`, and the builders themselves. -/
structure ByteBaseProg (p : Prog) : Prop extends MasterProg p where
  lStrLs1 : p.lookup "str_ls1" = some strLs1L
  lLitHash : p.lookup "lit_hash" = some litHash
  lLimbsEq : p.lookup "limbs_eq" = some limbsEq
  lLsMatch : p.lookup "ls_match" = some lsMatch
  lLsFind : p.lookup "ls_find" = some lsFind
  lLsPush : p.lookup "ls_push" = some lsPush
  lInternLs : p.lookup "intern_ls" = some internLs
  lLitMatch : p.lookup "lit_match" = some litMatch
  lLitFind : p.lookup "lit_find" = some litFind
  lLitPush : p.lookup "lit_push" = some litPush
  lInternLit : p.lookup "intern_lit" = some internLit
  lRomLit : p.lookup "rom_lit" = some L.Rom.romLit
  lConstEZero : p.lookup "const_e_zero" = some constEZeroL
  lByteArrayOfList : p.lookup "byte_array_of_list" = some byteArrayOfListL
  lByteListCons : p.lookup "byte_list_cons" = some byteListConsL
  lByteListNil : p.lookup "byte_list_nil" = some byteListNilL
  lByteNat : p.lookup "byte_nat" = some byteNatL
  lCharCode : p.lookup "char_code" = some charCodeL

section base
variable {vis : Word} {fe : IFEnv} {p : Prog}

/-! ## `str_ls1`, `const_e_zero` -/

/-- **`str_ls1` refines `internLsNode [u]` at the stage relation**: the push at the pool top,
then `intern_ls` over the one-word slice there. -/
theorem strLs1_ref (hB : ByteBaseProg p) (u : Word) :
    CallRef p "str_ls1" [u] (fun m a => StageR vis fe m a ∧ H u)
      (internLsNode [decI u]) (KeepPost vis fe decW0S) := by
  refine CallRef.of_succ fun n m a r m' ⟨hS, hu⟩ h => ?_
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (strLs1_spec p hB.lStrLs1 n _ u) h
  have hpool : PoolOK m := hS.check.arena.base.lit.1
  unfold ls1W at hW
  by_cases hlen : m.len64 (tierA POOL (m.top >>> 40)) ≤ m.top - (m.top >>> 40) <<< 40
  · simp only [hlen, ↓reduceIte] at hW; cases hW
  simp only [hlen, ↓reduceIte] at hW
  cases h1 : callW p n "intern_ls" [m.top, 1]
      ((m.set64 (tierA POOL (m.top >>> 40)) (m.top - (m.top >>> 40) <<< 40) u).set64 CTL 0
        (m.top + 1)) with
  | none => rw [h1] at hW; cases hW
  | some q =>
  obtain ⟨r₁, m₁⟩ := q
  rw [h1] at hW
  simp only [Option.some.injEq, Prod.mk.injEq] at hW
  obtain ⟨hr, hm⟩ := hW
  subst hm
  obtain ⟨hg, hpwv, htop⟩ := Grows.push1t m u hpool hlen
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, m₀ = (m.set64 (tierA POOL (m.top >>> 40)) (m.top - (m.top >>> 40) <<< 40)
      u).set64 CTL 0 (m.top + 1) := ⟨_, rfl⟩
  rw [← hm₀] at h1 hg hpwv htop
  have hA₀ : ArenaD m₀ a := ArenaD.grow m m₀ hg a hS.check.arena
  have hmo₀ : ModeOK m₀ := hS.check.mode.grows hg
  have hq : SliceOK m₀ m.top 1 := SliceOK.fresh hg htop
  have hk : sliceL (vpool m₀) m.top.toNat (1 : Word).toNat = lsWords [decI u] := by
    simp only [sliceL, lsWords]
    simp [hpwv, decI]
    exact (UInt64.toNat_inj.mp (by simp; omega)).symm
  have hpc : pcap m₀ < 2 ^ 64 := by rw [hg.pcapEq]; have := hpool.cap; omega
  have hcap : m.top.toNat + (1 : Word).toNat ≤ pcap m₀ := by have := hq.le; have := hg.cap; omega
  obtain ⟨s₂, hs₂, -, hI⟩ := triple_of_callW (s₀ := ⟨m₀, Locals.init []⟩)
    (internLs_spec p hB.lLitHash hB.lLimbsEq hB.lLsMatch hB.lLsFind hB.lLsPush hB.lInternLs n _
      m.top 1 hpc hcap) h1
  simp only at hs₂ hI
  rw [hs₂] at hI
  obtain ⟨ok, hA₃, res, hf₃⟩ := L.Front.internLs_D m₀ a hA₀ (r₁.headD 0) s'.mem m.top 1 hq
    [decI u] hk (ModeOK.slice0 hmo₀ hq) hI
  have hrun := AM.run_of_ok _ _ ok
  rw [res] at hrun
  obtain ⟨hca, hpi, -⟩ := internLsNode_keep _ _ _ _ hrun
  have hfr : MemFrame [POOL, POOL1, LSREC, tier1 LSREC, LSSLOT, tier1 LSSLOT, LSHP, tier1 LSHP]
      [0, 40, 41] m s'.mem :=
    ((grows_frame m m₀ hg).mono (by simp) (by simp)).trans
      (hf₃.mono (by simp [lsSch]) (by simp [lsSch]))
  obtain ⟨hS', hg'⟩ := StageR.of_walkM hS hA₃ hfr
    (by simp [tier1, POOL, POOL1, LSREC, LSSLOT, LSHP]) (by simp) (by simp only [cp, hca, hpi])
    (hmo₀.frame hf₃ (by simp [lsSch]) (by simp [lsSch]))
  have hw := consInternM_lt lsCS_wf hA₀.1.ls hI
  rw [hr] at hrun hw
  exact ⟨_, _, hrun, hS', hg', hw, rfl⟩

/-- **`const_e_zero` is its model `constEZeroW`** (generated). -/
l_model constEZero_specW (p : Prog) (hp : p.lookup "const_e_zero" = some constEZeroL)
  fns [hp ↦ constEZeroW list]
  specs [callW_spec p n "pin_word", callW_spec p n "str_ls1", callW_spec p n "intern_const"]
  grind [arena_grind] bind ntBW

/-- **`const_e_zero` refines core's `constEZero` at the stage relation**: `pin_word(53)` (the
pinned zero level), `str_ls1`, `intern_const`. -/
@[refines ConRon.Arena.constEZero]
theorem constEZero_ref (hB : ByteBaseProg p) (nm : Word) :
    CallRef p "const_e_zero" [nm] (fun m a => StageR vis fe m a ∧ H nm)
      (constEZero (decI nm)) (KeepPost vis fe decW0E) := by
  refine CallRef.of_sim (M := fun k mm => constEZeroW p (k + 1) mm nm)
    (fun k s₀ => constEZero_specW p hB.lConstEZero (k + 1) s₀ nm) fun k m a ⟨hS, hn⟩ => ?_
  rw [constEZeroW.arm1]; unfold constEZero zeroLevel
  refine Sim.ntB ((pinWord53_ref p hB.lPinWord).sim hS) fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((strLs1_ref hB (r1.headD 0)).sim ⟨hS1, hl1⟩)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  exact Sim.ntRet ((internConst_ref hB.toMasterProg nm (r2.headD 0) hn hl2).sim hS2)
    fun _ _ _ _ _ ⟨hS3, hg3, hl3, hx3⟩ => ⟨hS3, (hg1.trans hg2).trans hg3, hl3, hx3⟩

/-! ## `rom_lit` -/

/-- **`rom_lit(c)` refines the `Nat` literal `c`'s interning at the stage relation**: its limb
pushed at the pool top (none for `0`), then `intern_lit` over that slice. -/
theorem romLit_ref (hB : ByteBaseProg p) (c : Word) :
    CallRef p "rom_lit" [c] (StageR vis fe) (internE (.lit (.natVal c.toNat)))
      (KeepPost vis fe decW0E) := by
  intro n m a r m' hS h
  have hpool : PoolOK m := hS.check.arena.base.lit.1
  obtain ⟨s', rfl, -, hI⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (L.Rom.romLit_spec p hB.lLitHash hB.lLimbsEq hB.lLitMatch hB.lLitFind hB.lLitPush hB.lInternLit
      hB.lRomLit n _ c ⟨hpool.cap, hpool.top41⟩) h
  rw [L.Rom.romLitW_eq] at hI
  by_cases hlen : m.len64 (tierA POOL (m.top >>> 40)) ≤ (m.top &&& 1099511627775)
  · rw [ite_eq_left hlen] at hI; cases hI
  rw [ite_eq_right hlen] at hI
  by_cases hc : c = 0
  · rw [ite_eq_left hc] at hI
    have hsl0 : SliceOK m m.top 0 := ⟨by simp, by omega⟩
    obtain ⟨ok, hA', res, hf⟩ := L.Front.internLit_D m a hS.check.arena _ _ m.top 0 hsl0
      (by simp [Norm]) (ModeOK.slice0 hS.check.mode hsl0) hI
    have hrun := AM.run_of_ok _ _ ok
    rw [res] at hrun
    have hv : pv (vpool m) m.top.toNat (0 : Word).toNat = c.toNat := by subst hc; simp [pv]
    rw [hv] at hrun hA'
    obtain ⟨hS', hg'⟩ := StageR.of_walkM hS hA' hf (by simp [tier1, litSch, REC, SLOT])
      (by simp [litSch]) ((keeps_internE _).run hrun)
      (hS.check.mode.frame hf (by simp [litSch]) (by simp [litSch]))
    exact ⟨_, _, hrun, hS', hg', consInternM_lt litCS_wf hS.check.arena.base.lit.2 hI, rfl⟩
  · rw [ite_eq_right hc] at hI
    obtain ⟨hg, hq, hpwv⟩ := L.Rom.litWordMem_facts m c hpool hlen
    have hA₀ : ArenaD (L.Rom.litWordMem m c) a := ArenaD.grow m _ hg a hS.check.arena
    have hmo₀ : ModeOK (L.Rom.litWordMem m c) := hS.check.mode.grows hg
    obtain ⟨ok, hA', res, hf⟩ := L.Front.internLit_D _ a hA₀ _ _ m.top 1 hq
      (by intro _; simp [hpwv, hc]) (ModeOK.slice0 hmo₀ hq) hI
    have hrun := AM.run_of_ok _ _ ok
    rw [res] at hrun
    have hv : pv (vpool (L.Rom.litWordMem m c)) m.top.toNat (1 : Word).toNat = c.toNat := by
      simp [pv, wt, hpwv]
    rw [hv] at hrun hA'
    have hfr : MemFrame [POOL, POOL1, litSch.ra, tier1 litSch.ra, litSch.sa, tier1 litSch.sa]
        [0, litSch.ca, litSch.ca + 1] m s'.mem :=
      ((grows_frame m _ hg).mono (by simp) (by simp)).trans (hf.mono (by simp) (by simp))
    obtain ⟨hS', hg'⟩ := StageR.of_walkM hS hA' hfr (by simp [tier1, POOL, POOL1, litSch, REC, SLOT])
      (by simp [litSch]) ((keeps_internE _).run hrun)
      (hmo₀.frame hf (by simp [litSch]) (by simp [litSch]))
    exact ⟨_, _, hrun, hS', hg', consInternM_lt litCS_wf hA₀.1.lit.2 hI, rfl⟩

/-! ## The constructor forms -/

/-- **`byte_array_of_list` is its model `byteArrayOfListW`** (generated). -/
l_model byteArrayOfList_specW (p : Prog) (hp : p.lookup "byte_array_of_list" = some byteArrayOfListL)
  fns [hp ↦ byteArrayOfListW list]
  specs [callW_spec p n "pin_at", callW_spec p n "const_e_zero", callW_spec p n "const_e",
    callW_spec p n "mk_app"]
  grind [arena_grind] bind ntBW

@[refines ConRon.Arena.byteArrayOfList]
theorem byteArrayOfList_ref (hB : ByteBaseProg p) (l : Word) :
    CallRef p "byte_array_of_list" [l] (StageR vis fe) (byteArrayOfList (decE l))
      (KeepPost vis fe decW0E) := by
  refine CallRef.of_sim (M := fun k mm => byteArrayOfListW p (k + 1) mm l)
    (fun k s₀ => byteArrayOfList_specW p hB.lByteArrayOfList (k + 1) s₀ l) fun k m a hS => ?_
  rw [byteArrayOfListW.arm1]; unfold byteArrayOfList
  have hM := hB.toMasterProg
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 58 pinArrayMk rfl).sim hS)
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((constEZero_ref hB (r1.headD 0)).sim ⟨hS1, hl1⟩)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 59 pinUInt8 rfl).sim hS2)
    fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  refine Sim.ntB ((constE_ref hM (r3.headD 0)).sim ⟨hS3, hl3⟩)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  refine Sim.ntB ((mkApp_ref hM (r2.headD 0) (r4.headD 0)).sim hS4)
    fun r5 _ m5 a5 ⟨hS5, hg5, hl5, rfl⟩ => ?_
  refine Sim.ntB ((mkApp_ref hM (r5.headD 0) l).sim hS5)
    fun r6 _ m6 a6 ⟨hS6, hg6, hl6, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 56 pinByteArrayMk rfl).sim hS6)
    fun r7 _ m7 a7 ⟨hS7, hg7, hl7, rfl⟩ => ?_
  refine Sim.ntB ((constE_ref hM (r7.headD 0)).sim ⟨hS7, hl7⟩)
    fun r8 _ m8 a8 ⟨hS8, hg8, hl8, rfl⟩ => ?_
  exact Sim.ntRet ((mkApp_ref hM (r8.headD 0) (r6.headD 0)).sim hS8)
    fun _ _ _ _ _ ⟨hS9, hg9, hl9, hx9⟩ => ⟨hS9, hg1.trans (hg2.trans (hg3.trans (hg4.trans
      (hg5.trans (hg6.trans (hg7.trans (hg8.trans hg9))))))), hl9, hx9⟩

/-- **`byte_list_cons` is its model `byteListConsW`** (generated). -/
l_model byteListCons_specW (p : Prog) (hp : p.lookup "byte_list_cons" = some byteListConsL)
  fns [hp ↦ byteListConsW list]
  specs [callW_spec p n "pin_at", callW_spec p n "const_e_zero", callW_spec p n "const_e",
    callW_spec p n "mk_app"]
  grind [arena_grind] bind ntBW

@[refines ConRon.Arena.byteListCons]
theorem byteListCons_ref (hB : ByteBaseProg p) (x l : Word) :
    CallRef p "byte_list_cons" [x, l] (StageR vis fe) (byteListCons (decE x) (decE l))
      (KeepPost vis fe decW0E) := by
  refine CallRef.of_sim (M := fun k mm => byteListConsW p (k + 1) mm x l)
    (fun k s₀ => byteListCons_specW p hB.lByteListCons (k + 1) s₀ x l) fun k m a hS => ?_
  rw [byteListConsW.arm1]; unfold byteListCons
  have hM := hB.toMasterProg
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 9 pinListCons rfl).sim hS)
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((constEZero_ref hB (r1.headD 0)).sim ⟨hS1, hl1⟩)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 59 pinUInt8 rfl).sim hS2)
    fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  refine Sim.ntB ((constE_ref hM (r3.headD 0)).sim ⟨hS3, hl3⟩)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  refine Sim.ntB ((mkApp_ref hM (r2.headD 0) (r4.headD 0)).sim hS4)
    fun r5 _ m5 a5 ⟨hS5, hg5, hl5, rfl⟩ => ?_
  refine Sim.ntB ((mkApp_ref hM (r5.headD 0) x).sim hS5)
    fun r6 _ m6 a6 ⟨hS6, hg6, hl6, rfl⟩ => ?_
  exact Sim.ntRet ((mkApp_ref hM (r6.headD 0) l).sim hS6)
    fun _ _ _ _ _ ⟨hS7, hg7, hl7, hx7⟩ => ⟨hS7, hg1.trans (hg2.trans (hg3.trans (hg4.trans
      (hg5.trans (hg6.trans hg7))))), hl7, hx7⟩

/-- **`byte_list_nil` is its model `byteListNilW`** (generated). -/
l_model byteListNil_specW (p : Prog) (hp : p.lookup "byte_list_nil" = some byteListNilL)
  fns [hp ↦ byteListNilW list]
  specs [callW_spec p n "pin_at", callW_spec p n "const_e_zero", callW_spec p n "const_e",
    callW_spec p n "mk_app"]
  grind [arena_grind] bind ntBW

@[refines ConRon.Arena.byteListNil]
theorem byteListNil_ref (hB : ByteBaseProg p) :
    CallRef p "byte_list_nil" [] (StageR vis fe) byteListNil (KeepPost vis fe decW0E) := by
  refine CallRef.of_sim (M := fun k mm => byteListNilW p (k + 1) mm)
    (fun k s₀ => byteListNil_specW p hB.lByteListNil (k + 1) s₀) fun k m a hS => ?_
  rw [byteListNilW.arm1]; unfold byteListNil
  have hM := hB.toMasterProg
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 8 pinListNil rfl).sim hS)
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((constEZero_ref hB (r1.headD 0)).sim ⟨hS1, hl1⟩)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 59 pinUInt8 rfl).sim hS2)
    fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  refine Sim.ntB ((constE_ref hM (r3.headD 0)).sim ⟨hS3, hl3⟩)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  exact Sim.ntRet ((mkApp_ref hM (r2.headD 0) (r4.headD 0)).sim hS4)
    fun _ _ _ _ _ ⟨hS5, hg5, hl5, hx5⟩ => ⟨hS5, hg1.trans (hg2.trans (hg3.trans (hg4.trans hg5))),
      hl5, hx5⟩

/-! ## The projection towers' terms -/

/-- **`byte_nat` is its model `byteNatW`** (generated). -/
l_model byteNat_specW (p : Prog) (hp : p.lookup "byte_nat" = some byteNatL)
  fns [hp ↦ byteNatW list]
  specs [callW_spec p n "pin_at", callW_spec p n "mk_proj"]
  grind [arena_grind] bind ntBW

@[refines ConRon.Arena.byteNat]
theorem byteNat_ref (hB : ByteBaseProg p) (x : Word) :
    CallRef p "byte_nat" [x] (StageR vis fe) (byteNat (decE x)) (KeepPost vis fe decW0E) := by
  refine CallRef.of_sim (M := fun k mm => byteNatW p (k + 1) mm x)
    (fun k s₀ => byteNat_specW p hB.lByteNat (k + 1) s₀ x) fun k m a hS => ?_
  rw [byteNatW.arm1]; unfold byteNat
  have hM := hB.toMasterProg
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 59 pinUInt8 rfl).sim hS)
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((mkProj_ref hM (r1.headD 0) 0 x).sim hS1)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 61 pinBitVec rfl).sim hS2)
    fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  refine Sim.ntB ((mkProj_ref hM (r3.headD 0) 0 (r2.headD 0)).sim hS3)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 62 pinFin rfl).sim hS4)
    fun r5 _ m5 a5 ⟨hS5, hg5, hl5, rfl⟩ => ?_
  exact Sim.ntRet ((mkProj_ref hM (r5.headD 0) 0 (r4.headD 0)).sim hS5)
    fun _ _ _ _ _ ⟨hS6, hg6, hl6, hx6⟩ => ⟨hS6, hg1.trans (hg2.trans (hg3.trans (hg4.trans
      (hg5.trans hg6)))), hl6, hx6⟩

/-- **`char_code` is its model `charCodeW`** (generated). -/
l_model charCode_specW (p : Prog) (hp : p.lookup "char_code" = some charCodeL)
  fns [hp ↦ charCodeW list]
  specs [callW_spec p n "pin_at", callW_spec p n "mk_proj"]
  grind [arena_grind] bind ntBW

@[refines ConRon.Arena.charCode]
theorem charCode_ref (hB : ByteBaseProg p) (c : Word) :
    CallRef p "char_code" [c] (StageR vis fe) (charCode (decE c)) (KeepPost vis fe decW0E) := by
  refine CallRef.of_sim (M := fun k mm => charCodeW p (k + 1) mm c)
    (fun k s₀ => charCode_specW p hB.lCharCode (k + 1) s₀ c) fun k m a hS => ?_
  rw [charCodeW.arm1]; unfold charCode
  have hM := hB.toMasterProg
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 10 pinChar rfl).sim hS)
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((mkProj_ref hM (r1.headD 0) 0 c).sim hS1)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 63 pinUInt32 rfl).sim hS2)
    fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  refine Sim.ntB ((mkProj_ref hM (r3.headD 0) 0 (r2.headD 0)).sim hS3)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 61 pinBitVec rfl).sim hS4)
    fun r5 _ m5 a5 ⟨hS5, hg5, hl5, rfl⟩ => ?_
  refine Sim.ntB ((mkProj_ref hM (r5.headD 0) 0 (r4.headD 0)).sim hS5)
    fun r6 _ m6 a6 ⟨hS6, hg6, hl6, rfl⟩ => ?_
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 62 pinFin rfl).sim hS6)
    fun r7 _ m7 a7 ⟨hS7, hg7, hl7, rfl⟩ => ?_
  exact Sim.ntRet ((mkProj_ref hM (r7.headD 0) 0 (r6.headD 0)).sim hS7)
    fun _ _ _ _ _ ⟨hS8, hg8, hl8, hx8⟩ => ⟨hS8, hg1.trans (hg2.trans (hg3.trans (hg4.trans
      (hg5.trans (hg6.trans (hg7.trans hg8)))))), hl8, hx8⟩

end base

end L.Ind
