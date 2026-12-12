module

import ConAgua.Arena.GrindAttr
import ConAgua.Arena.IndGrindAttr
import ConAgua.L.GrindAttr
import ConRon.Bridge.Grind
public import ConAgua.Arena.IndMaster
public import ConAgua.Arena.SimLib
import all ConAgua.Arena.IndSum
public import ConAgua.Arena.StripTeleSpec
import ConAgua.Arena.DeclCanonConst
import ConAgua.Arena.IndInstallSpec.BlockCapsAt
import ConAgua.Arena.IndPartsSpec.BlockRecNamesUnreserved
import ConAgua.Arena.IndSim
import ConAgua.Arena.IndSumSpec.ConsSumCtors
import ConAgua.Arena.IndSumSpec.TblProg
import ConAgua.Arena.RecLayout.RuleDec
import ConAgua.L.ModelGen
import ConAgua.L.WordOff
public import ConAgua.Arena.IWFrame
public import ConAgua.Arena.IndDecStab
public import ConAgua.Arena.IndSum

@[expose] public section

/-!
# SumRules: shared pieces of the sum stage's proofs

What is left of `sumRules`' refinement (the twin removed `sumRules`, and L with it): the
relational-model step `sumSim_of_relW`, a pointer-list write `sumDecPL_write`, the rule decoder
`rlDec` and `sumToNat_succ`.
-/

noncomputable section

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena

/-! ## Shared pieces -/

/-- **A real callee's `RelW` fact as a `Sim`** of its model run. -/
theorem sumSim_of_relW {α : Type} {W : Mem → List Word → Option (List Word × Mem)} {args : List Word}
    {pre : Mem → AState → Prop} {op : AM α} {post : Mem → Mem → AState → List Word → α → Prop}
    {m : Mem} {a : AState} (h : RelW W args pre op post) (hp : pre m a) :
    Sim (W m args) op a (fun r x m' a' => post m m' a' r x) :=
  fun r m' e => h m m' a r e hp

/-- **A pointer written right after a decoded prefix** extends it by the pointer's record. -/
theorem sumDecPL_write {α : Type} (m : Mem) (f : Nat → Option α) (o j : Nat) (w v : Word)
    (acc : List α) (x : α) (hw : w.toNat = o + j) (hsz : o + j < (m.arr64 IW).size)
    (h : decPL m f o j = some acc) (hx : f v.toNat = some x) :
    decPL (m.set64 IW w v) f o (j + 1) = some (acc ++ [x]) := by
  unfold decPL at h ⊢
  rw [List.range_succ, List.mapM_append]
  have e1 : (List.range j).mapM (fun i => do f (← iwN (m.set64 IW w v) (o + i))) =
      (List.range j).mapM (fun i => do f (← iwN m (o + i))) := by
    apply mapM_congr_of
    intro i hi
    have hi' : i < j := List.mem_range.mp hi
    simp only [iwN, nat?, iwA, aread_apply, set64IW_get]
    rw [ite_eq_right (by omega)]
  rw [e1, h]
  simp [iwN, nat?, iwA, aread_apply, set64IW_get, hw, hsz, hx]

/-- The rule decoder. -/
abbrev rlDec (m : Mem) (q : Nat) : Option IRecRule := decRule (erecP m) q

theorem sumToNat_succ {w : Word} (h : w.toNat < 2 ^ 64 - 1) : (w + 1).toNat = w.toNat + 1 := by
  rw [UInt64.toNat_add]; simp; omega

end L.Ind

end
