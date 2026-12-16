module

public import ConAgua.Arena.IndCallM
public import ConAgua.Arena.IndPosSpec.NestBlockOfKey
import ConAgua.Arena.GrindAttr
import ConAgua.Arena.IndGrindAttr
import ConAgua.L.GrindAttr
import ConAgua.Arena.IndCopy2
import ConRon.Bridge.Grind
import Std.Tactic.BVDecide.Normalize.Bool
import all ConAgua.Arena.IndIface

@[expose] public section

/-!
# CheckStructFieldSortsISucc

The twin's `checkStructFieldSortsI` at `j + 1` with its universe bound named (`sfbT`).
-/

noncomputable section

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena

local notation "V" => ConLeche.CheckMode.verified

/-! ## The relation to the twin -/

/-- The twin's universe bound for one field (`checkStructFieldSortsI`'s middle, verbatim). -/
def sfbT (isProp large : Bool) (s : LIdx) (idxArgs : List EIdx) (fv : EIdx) (u : LIdx) : AM Unit := do
  if !isProp then do
    let lu ← readLevelM u
    let ls ← readLevelM s
    unless ConLeche.Level.leq lu ls do
      fail (.invalid "a constructor field lives in a larger universe than its inductive type")
  else if large then do
    let z ← zeroLevel
    unless (← lvlEq? u z) || idxArgs.contains fv do
      fail (.invalid "direct sum: large eliminator with a non-propositional \
        field outside the indices")

/-- **`checkStructFieldSortsI` at `j + 1`**, its steps named. -/
theorem checkStructFieldSortsI_succ (fe : IFEnv) (isProp large : Bool) (s : LIdx) (nP : Nat)
    (fvs idxArgs : List EIdx) (j : Nat) :
    checkStructFieldSortsI V fe isProp large s nP fvs idxArgs (j + 1) = (do
      let fv ← unwrapOr fvs[j]? (.internal "direct sum: field index")
      let t ← fvarTypeD fv
      let ty ← inferTypeCore V fe checkFuel (nP + j) t
      let u ← ensureSortCore V fe checkFuel (nP + j) ty
      sfbT isProp large s idxArgs fv u
      checkStructFieldSortsI V fe isProp large s nP fvs idxArgs j) := by
  rw [checkStructFieldSortsI]
  simp only [sfbT]
  congr; funext fv; congr; funext t; congr; funext ty; congr; funext u
  cases isProp <;> cases large <;>
    simp only [Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true, bind_assoc,
      pure_bind]
  all_goals first
    | rfl
    | (congr; funext lu; congr; funext ls; split <;> simp; done)
    | (congr; funext z; congr; funext d; split <;> simp; done)

/-- **A handle written right before a decoded slice** extends it at the front. -/
theorem sumDecHL_write_front {k : IdxKind} (m : Mem) (o kk : Nat) (w v : Word) (acc : List (Idx k))
    (hw : w.toNat = o) (hsz : o < (m.arr64 IW).size) (hv : HW v)
    (h : decHL m (o + 1) kk = some acc) :
    decHL (m.set64 IW w v) o (kk + 1) = some (decI v :: acc) := by
  simp only [decHL, hslice?_succ] at h ⊢
  have e1 : (hslice? (iwA (m.set64 IW w v)) (o + 1) kk : Option (List (Idx k))) =
      hslice? (iwA m) (o + 1) kk :=
    hslice?_congr _ _ _ _ _ fun i _ => by simp only [iwA, aread_apply, set64IW_get]; rw [ite_eq_right (by omega)]
  have e0 : (hd? (iwA (m.set64 IW w v)) o : Option (Idx k)) = some (decI v) := by
    simp [hd?, iwA, aread_apply, set64IW_get, hw, hsz, hv]
  rw [e1, e0, h]; rfl

end L.Ind

end
