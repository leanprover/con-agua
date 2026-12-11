module

public import ConAgua.Arena.StrLit
public import ConAgua.Arena.WhnfBase
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.Front.UnescapeLink
import Std.WP.Triple.SpecLemmas
import all ConAgua.Arena.StrLit

@[expose] public section

/-!
# `str_ls1`: its model and spec (lane `ronsync17`, helper `ronsync17-byte`)

The one-element level list `str_ls1(u)` (the pool push, then `intern_ls`), shared by the string
literal leaves under `CoreS` (`StrLitBase.lean`, `ls1_call`) and the `StageR` refinement of
`const_e_zero` (`DeclByteBase.lean`), so that the latter needs none of the core.
-/

open ConRon.Arena
open Std.WP
open scoped Lean.Order

set_option experimental.vcgen true

namespace L.Arena

/-! ## `str_ls1` -/

/-- The model of `str_ls1`: the handle `u` at the pool top (in the top's tier, relative to its
base), the top moved past it, then `intern_ls(top, 1)`. -/
def ls1W (p : Prog) (n : Nat) (m : Mem) (u : Word) : Option (Word × Mem) :=
  if m.len64 (tierA POOL (m.top >>> 40)) ≤ m.top - (m.top >>> 40) <<< 40 then none
  else match callW p n "intern_ls" [m.top, 1]
      ((m.set64 (tierA POOL (m.top >>> 40)) (m.top - (m.top >>> 40) <<< 40) u).set64 CTL 0 (m.top + 1)) with
    | none => none
    | some (r, m') => some (r.headD 0, m')

/-- **A one-word push at the top** (`POOL⟨⦃top⦄.tier⟩[top - ⦃top⦄.base] := v; CTL[0] := top + 1`,
inside the top's tier array): the pool grew, and the new word is `v`. -/
theorem Grows.push1t (m : Mem) (v : Word) (h : PoolOK m)
    (hs : ¬ m.len64 (tierA POOL (m.top >>> 40)) ≤ m.top - (m.top >>> 40) <<< 40) :
    Grows m ((m.set64 (tierA POOL (m.top >>> 40)) (m.top - (m.top >>> 40) <<< 40) v).set64 CTL 0
      (m.top + 1)) ∧
    (vpool ((m.set64 (tierA POOL (m.top >>> 40)) (m.top - (m.top >>> 40) <<< 40) v).set64 CTL 0
      (m.top + 1)))[m.top.toNat]? = some v ∧
    ((m.set64 (tierA POOL (m.top >>> 40)) (m.top - (m.top >>> 40) <<< 40) v).set64 CTL 0
      (m.top + 1)).top = m.top + 1 := by
  have h41 := h.top41
  have hsz := h.small.tier (m.top >>> 40)
  rw [ConAgua.Front.UnescapeLink.tag_sub_base] at hs ⊢
  have hlen : (m.len64 (tierA POOL (m.top >>> 40))).toNat = (m.arr64 (tierA POOL (m.top >>> 40))).size := by
    simp only [Mem.len64]; exact UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  have hlt : (m.top &&& 1099511627775).toNat < (m.arr64 (tierA POOL (m.top >>> 40))).size := by
    rw [UInt64.not_le, UInt64.lt_iff_toNat_lt, hlen] at hs; exact hs
  have hv := vpool_stidx0 m m.top v h41 hlt (by omega)
  have hg := Grows.write m _ 1 h (PFrame.set64 _ _ _ (PFrame.refl _))
    (by rw [hv]; intro j hj; rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
      ite_eq_right (by omega)]) (by simp only [UInt64.toNat_one]; omega)
  refine ⟨hg, ?_, Mem.top_set64 _ _ (by rw [arr64_set64_tier_ne _ _ _ _ _ (by decide)]; exact h.ctl)⟩
  rw [vpool_set64_ne _ _ _ _ (by decide), hv, Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds, ite_eq_left rfl, ite_eq_left (by rw [vpool_size]; exact h41)]

theorem strLs1_spec (p : Prog) (hp : p.lookup "str_ls1" = some strLs1L) (n : Nat) (s₀ : St)
    (u : Word) :
    ⦃fun s => s = s₀⦄ invoke p (exec p (n + 1)) "str_ls1" [u]
    ⦃fun r s' => LocEq s' s₀ ∧ ls1W p n s₀.mem u = some (r.headD 0, s'.mem); ⊤⦄ := by
  rw [invoke_eq _ hp]
  simp only [callFn, strLs1L]
  sym only [lang_grind, arena_grind] =>
    vcgen [evalE_tagE, evalE_idxAE, evalE_idxGE, exec, step, evalE, evalC, evalArgs, setLoc, setLocs, ld64, st64,
      callW_spec p n "intern_ls"] <;>
    finish [ls1W, Mem.top]

end L.Arena
