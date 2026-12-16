module

public import ConAgua.Arena.LevelNz
public import ConAgua.Arena.LevelHeapRel
import ConAgua.Census.Attr
public import ConLeche.Kernel.Level
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop

@[expose] public section

/-!
# `lv_nz` is `isNeverZero`

Under the decoder `LvR` (`LevelHeapRel.lean`), by induction on the L fuel, one case per
constructor of the argument's derivation.
-/

namespace L.Arena

open ConLeche

variable {N : Word → Name → Prop}

/-! ## `isNeverZero` -/

/-- **`lv_nz` is `isNeverZero`.** -/
@[refines ConLeche.Level.isNeverZero]
theorem nzW_ok (n : Nat) : ∀ (m : Mem) (p x : Word) (L : Level),
    LvR N m p L → nzW n m p = some x → x = if Level.isNeverZero L then 1 else 0 := by
  induction n with
  | zero => intro m p x L _ h; simp [nzW] at h
  | succ n ih =>
    intro m p x L hp h
    cases hp with
    | zero hv =>
      rw [nzW.arm4 n m p (by simp [lvG, hv]) (by simp [lvG, hv]) (by simp [lvG, hv])] at h
      simp at h; simp [Level.isNeverZero, h]
    | param hv _ =>
      rw [nzW.arm4 n m p (by simp [lvG, hv]) (by simp [lvG, hv]) (by simp [lvG, hv])] at h
      simp at h; simp [Level.isNeverZero, h]
    | succ hv _ =>
      rw [nzW.arm1 n m p (by simp [lvG, hv])] at h; simp at h; simp [Level.isNeverZero, h]
    | imax hv _ hb =>
      rw [nzW.arm3 n m p (by simp [lvG, hv]) (by simp [lvG, hv]) (by simp [lvG, hv]),
        (lv_fields hv).2.2] at h
      rw [ih _ _ _ _ hb h]
      rfl
    | @max _ a b l r hv ha hb =>
      rw [nzW.arm2 n m p (by simp [lvG, hv]) (by simp [lvG, hv]), (lv_fields hv).2.1,
        (lv_fields hv).2.2] at h
      cases e : nzW n m _ with
      | none => rw [e] at h; simp [nzW.k_lv_nz] at h
      | some y =>
        rw [e] at h
        have hy := ih _ _ _ _ ha e
        by_cases hy0 : y = 0
        · subst hy0; rw [nzW.k_lv_nz.arm2 _ _ _ _ (by simp)] at h
          rw [ih _ _ _ _ hb h]
          have hl : Level.isNeverZero l = false := by
            revert hy; cases Level.isNeverZero l <;> simp
          simp [Level.isNeverZero, hl]
        · rw [nzW.k_lv_nz.arm1 _ _ _ _ hy0] at h; simp at h
          have hl : Level.isNeverZero l = true := by
            revert hy; cases Level.isNeverZero l <;> simp_all
          simp [Level.isNeverZero, hl, ← h]

end L.Arena
