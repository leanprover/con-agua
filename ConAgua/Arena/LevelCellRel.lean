module

public import ConAgua.Arena.LevelHeapRel
public import ConAgua.Arena.LpCol
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop

@[expose] public section

/-!
# Heap cells and the plumbing of the level comparison's refinements

A heap cell (`Cell`), an allocation as a cell (`cell_mk`), the code after a call that returned
(`bindK`, `bindR`, `bindT` for two results), name words compared as names (`name_beq`), and the
offset arithmetic below `2^62` (`succ_off`, `off_lt`, `off_succ_lt`). Shared by
`LevelFlatRel.lean`, `LevelNormRel.lean`, `LevelNormGoRel.lean` and `LevelEquivRel.lean`.
-/

namespace L.Arena

open ConLeche ConLeche.Level

variable {N : Word → Name → Prop} {m m' : Mem}

/-! ## Cells -/

/-- A heap cell: `p` is not the empty list and views as `[a, b, c]`. -/
def Cell (m : Mem) (p a b c : Word) : Prop := p ≠ 0 ∧ lvNodeW m p = [a, b, c]

theorem Cell.mono (he : HeapExt m m') {p a b c : Word} (h : Cell m p a b c) : Cell m' p a b c :=
  ⟨h.1, by rw [he.view p (by rw [h.2]; simp)]; exact h.2⟩

theorem Cell.fields {p a b c : Word} (h : Cell m p a b c) :
    lvG m p = a ∧ lvA m p = b ∧ lvB m p = c := lv_fields h.2

/-- An allocation is not the empty list. -/
theorem lhMkW_ne {g a b r : Word} (h : lhMkW m g a b = some (r, m')) : r ≠ 0 := by
  simp only [lhMkW] at h
  split at h
  · simp at h
  · rename_i hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    simp only [not_or, ne_eq, Decidable.not_not] at hc
    have h40 := congrArg UInt64.toNat hc.1
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] at h40
    intro e
    have := congrArg UInt64.toNat e
    rw [UInt64.toNat_add] at this
    simp at this
    omega

/-- An allocation is a cell, and the heap only grows. -/
theorem cell_mk {g a b r : Word} (h : lhMkW m g a b = some (r, m')) :
    HeapExt m m' ∧ Cell m' r g a b :=
  ⟨(lhMkW_ext h).1, lhMkW_ne h, (lhMkW_ext h).2.1⟩

/-! ## Calls that returned -/

/-- The code after a call that returns: the call returned. -/
theorem bindK {β : Type} {K : Option (Word × Mem) → Option β} (hn : K none = none)
    {o : Option (Word × Mem)} {r : β} (h : K o = some r) :
    ∃ x m₁, o = some (x, m₁) ∧ K (some (x, m₁)) = some r := by
  cases o with
  | none => rw [hn] at h; cases h
  | some w => exact ⟨w.1, w.2, rfl, h⟩

/-- The code after a read-only call that returns: the call returned. -/
theorem bindR {β : Type} {K : Option Word → Option β} (hn : K none = none) {o : Option Word}
    {r : β} (h : K o = some r) : ∃ x, o = some x ∧ K (some x) = some r := by
  cases o with
  | none => rw [hn] at h; cases h
  | some w => exact ⟨w, rfl, h⟩

/-- The offset after a `succ`: below the bound, no wrap-around. -/
theorem succ_off {k : Word} (hk : k >>> 62 = 0) :
    (k + 1).toNat = k.toNat + 1 ∧ (k + 1).toNat ≤ 2 ^ 62 := by
  have h := congrArg UInt64.toNat hk
  simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] at h
  have : (k + 1).toNat = k.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  omega

/-- The code after a call with two results that returns: the call returned. -/
theorem bindT {β : Type} {K : Option (Word × Word × Mem) → Option β} (hn : K none = none)
    {o : Option (Word × Word × Mem)} {r : β} (h : K o = some r) :
    ∃ x y m₁, o = some (x, y, m₁) ∧ K (some (x, y, m₁)) = some r := by
  cases o with
  | none => rw [hn] at h; cases h
  | some w => exact ⟨w.1, w.2.1, w.2.2, rfl, h⟩

/-! ## Names and offsets -/

theorem name_beq (hN : NameRel N) {x y : Word} {X Y : Name} (hx : N x X) (hy : N y Y) :
    (x = y) ↔ (X = Y) :=
  ⟨fun e => hN.fn _ _ _ (e ▸ hx) hy, fun e => hN.inj _ _ _ hx (e ▸ hy)⟩

theorem off_lt {a b : Word} : a < b ↔ a.toNat < b.toNat := UInt64.lt_iff_toNat_lt

theorem off_succ_lt {a b : Word} (ha : a.toNat ≤ 2 ^ 62) : a + 1 < b ↔ a.toNat + 1 < b.toNat := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; simp; omega

end L.Arena
