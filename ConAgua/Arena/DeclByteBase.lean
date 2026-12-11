module

public import ConAgua.Arena.DeclNatBase
public import ConAgua.Arena.StrLs1
public import ConAgua.Arena.LitProj
public import ConAgua.Arena.DeclArmsByte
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

end base

end L.Ind
