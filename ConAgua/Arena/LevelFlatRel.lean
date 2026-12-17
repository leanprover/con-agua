module

public import ConAgua.Arena.LevelFlat
public import ConAgua.Arena.LevelCellRel
public import ConLeche.Verify.Level
import ConAgua.Census.Attr
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop

@[expose] public section

/-!
# The cheap stage is sound, and the simple levels are con-leche's

Under the decoder `LvR` (`LevelHeapRel.lean`) and `FlR` (a flat list, `[b, k, next]` cells, as a
`List (Level × Nat)` read by con-leche's `evalFlat`). The order of a flat list is the base
pointer's word (`fl_ins`), not con-leche's hash order, so the refinement is semantic: every
operation is exact for `evalFlat` (`flatW_ok`: the flat list of a level is the level everywhere),
`flLeW_ok` is `flatLe`'s soundness and `flBeqW_ok` the list equality's. The simple levels are
con-leche's functions exactly: `isSimpleW_ok`, `simpleLeW_ok`.
-/

namespace L.Arena

open ConLeche ConLeche.Level

variable {N : Word → Name → Prop} {m m' : Mem}

/-- **A flat list**: `p` is the list `F` of offset bases. -/
inductive FlR (N : Word → Name → Prop) (m : Mem) : Word → List (Level × Nat) → Prop
  | nil : FlR N m 0 []
  | cons {p b k nx : Word} {B : Level} {F : List (Level × Nat)} :
      Cell m p b k nx → LvR N m b B → k.toNat ≤ 2 ^ 62 → FlR N m nx F →
      FlR N m p ((B, k.toNat) :: F)

theorem FlR.mono (he : HeapExt m m') {p : Word} {F : List (Level × Nat)} (h : FlR N m p F) :
    FlR N m' p F := by
  induction h with
  | nil => exact .nil
  | cons hc hb hk _ ih => exact .cons (hc.mono he) (hb.mono he) hk ih

/-! ## The operations -/

/-- **`fl_ins` is `flatIns`, up to the order.** -/
@[refines_part ConLeche.Level.flatIns "value"]
theorem flInsW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {b k fs r : Word} {B : Level}
    {F : List (Level × Nat)}, LvR N m b B → k.toNat ≤ 2 ^ 62 → FlR N m fs F →
    flInsW n m b k fs = some (r, m') → HeapExt m m' ∧ ∃ F', FlR N m' r F' ∧
      ∀ φ, evalFlat φ F' = max (eval φ B + k.toNat) (evalFlat φ F) := by
  sorry

/-- **`fl_union` is `flatUnion`, up to the order.** -/
@[refines_part ConLeche.Level.flatUnion "value"]
theorem flUnionW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {a b r : Word}
    {A B : List (Level × Nat)}, FlR N m a A → FlR N m b B → flUnionW n m a b = some (r, m') →
    HeapExt m m' ∧ ∃ F', FlR N m' r F' ∧ ∀ φ, evalFlat φ F' = max (evalFlat φ A) (evalFlat φ B) := by
  sorry

/-- **`fl_prune` is `flatPrune`, up to the order.** -/
@[refines_part ConLeche.Level.flatPrune "value"]
theorem flPruneW_ok (n : Nat) {fs r : Word} {F : List (Level × Nat)} (hf : FlR N m fs F)
    (h : flPruneW n m fs = some (r, m')) :
    HeapExt m m' ∧ ∃ F', FlR N m' r F' ∧ ∀ φ, evalFlat φ F' = evalFlat φ F := by
  sorry

/-- **`fl_succ` is `flatSucc`.** -/
@[refines_part ConLeche.Level.flatSucc "value"]
theorem flSuccW_ok (n : Nat) {fs r : Word} {F : List (Level × Nat)} (hf : FlR N m fs F)
    (h : flSuccW n m fs = some (r, m')) :
    HeapExt m m' ∧ ∃ F', FlR N m' r F' ∧ ∀ φ, evalFlat φ F' = evalFlat φ F + 1 := by
  sorry

/-- **`add_off` is `addOffset`.** -/
@[refines ConLeche.Level.addOffset]
theorem addOffW_ok (n : Nat) : ∀ {m m' : Mem} {b k r : Word} {B : Level}, LvR N m b B →
    addOffW n m b k = some (r, m') → HeapExt m m' ∧ LvR N m' r (addOffset B k.toNat) := by
  sorry

/-- **`fl_to_level` is `flatToLevel`.** -/
@[refines ConLeche.Level.flatToLevel]
theorem flToLevelW_ok (n : Nat) : ∀ {m m' : Mem} {fs r : Word} {F : List (Level × Nat)},
    FlR N m fs F → flToLevelW n m fs = some (r, m') →
    HeapExt m m' ∧ LvR N m' r (flatToLevel F) := by
  sorry

/-- **`fl_any_off`: a piece with an offset.** -/
@[refines_part ConLeche.Level.flat "any offset"]
theorem flAnyOffW_ok (n : Nat) : ∀ {fs z : Word} {F : List (Level × Nat)}, FlR N m fs F →
    flAnyOffW n m fs = some z → z = b2w (F.any fun e => e.2 != 0) := by
  sorry

/-- **`fl_beq` is sound for the list equality.** -/
@[refines_part ConLeche.Level.flat "=="]
theorem flBeqW_ok (hN : NameRel N) (n : Nat) : ∀ {a b z : Word} {A B : List (Level × Nat)},
    FlR N m a A → FlR N m b B → flBeqW n m a b = some z → z ≠ 0 → A = B := by
  sorry

/-- **`flat` is exact: the flat list of a level is the level everywhere.** -/
@[refines_part ConLeche.Level.flat "value"]
theorem flatW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {l r : Word} {L : Level},
    LvR N m l L → flatW n m l = some (r, m') →
    HeapExt m m' ∧ ∃ F, FlR N m' r F ∧ ∀ φ, evalFlat φ F = eval φ L := by
  sorry

/-- **`fl_le` is sound: `flatLe`'s soundness.** -/
@[refines_part ConLeche.Level.flatLe "sound"]
theorem flLeW_ok (hN : NameRel N) (n : Nat) : ∀ {a b z : Word} {A B : List (Level × Nat)},
    FlR N m a A → FlR N m b B → flLeW n m a b = some z → z ≠ 0 →
      ∀ φ, evalFlat φ A ≤ evalFlat φ B := by
  sorry

/-! ## Simple levels -/

/-- **`is_simple` is `isSimple`.** -/
@[refines ConLeche.Level.isSimple]
theorem isSimpleW_ok (n : Nat) : ∀ {l z : Word} {L : Level}, LvR N m l L →
    isSimpleW n m l = some z → z = b2w (isSimple L) := by
  sorry

/-- **`simple_le` is `simpleLe`** (on simple levels). -/
@[refines ConLeche.Level.simpleLe]
theorem simpleLeW_ok (hN : NameRel N) (n : Nat) {l r z : Word} {L R : Level}
    (hl : LvR N m l L) (hr : LvR N m r R) (hsl : isSimple L = true) (hsr : isSimple R = true)
    (h : simpleLeW n m l r = some z) : z = b2w (simpleLe L R) := by
  sorry

end L.Arena
