module

public import ConAgua.Arena.LevelFlat
public import ConAgua.Arena.LevelCellRel
public import ConAgua.Arena.LpCol
public import ConLeche.Verify.Level
import ConAgua.Census.Attr
-- `import all`: the proofs unfold `evalFlat`, `evalList`, `pieceEval` and `Holds`, which
-- `ConLeche.Verify.Level` does not expose.
import all ConLeche.Verify.Level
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

/-! ## Helpers -/

theorem FlR.zero {F : List (Level × Nat)} (h : FlR N m 0 F) : F = [] := by
  cases h with
  | nil => rfl
  | cons hc _ _ _ => exact absurd rfl hc.1

/-- The tag `0` is the level `0`. -/
theorem lvR_g0 {p : Word} {B : Level} (h : LvR N m p B) : lvG m p = 0 ↔ B = .zero := by
  cases h with
  | zero hv => simp [(lv_fields hv).1]
  | succ hv _ => simp [(lv_fields hv).1]
  | max hv _ _ => simp [(lv_fields hv).1]
  | imax hv _ _ => simp [(lv_fields hv).1]
  | param hv _ => simp [(lv_fields hv).1]

theorem lvEq_ne (hN : NameRel N) (n : Nat) {p q x : Word} {l r : Level} (hl : LvR N m p l)
    (hr : LvR N m q r) (h : lvEqW n m p q = some x) : x ≠ 0 ↔ l = r := by
  rw [lvEqW_ok hN n _ _ _ _ _ hl hr h]
  by_cases e : l = r <;> simp [Level.beq, e]

theorem word_ne0 {k : Word} (h : k ≠ 0) : k.toNat ≠ 0 :=
  fun e => h (UInt64.toNat_inj.mp (by simpa using e))

theorem evalFlat_map_succ (φ : Name → Nat) : ∀ (F : List (Level × Nat)), F ≠ [] →
    evalFlat φ (F.map fun e => (e.1, e.2 + 1)) = evalFlat φ F + 1
  | [], h => absurd rfl h
  | [e], _ => by simp [evalFlat]; omega
  | e :: e' :: F, _ => by
    have ih := evalFlat_map_succ φ (e' :: F) (by simp)
    simp only [List.map_cons] at ih ⊢
    simp only [evalFlat] at ih ⊢
    rw [ih]; omega

theorem evalFlat_drop {F : List (Level × Nat)} {c : Nat} (hc : ∀ e ∈ F, e.1 = .zero → e.2 ≤ c)
    {g : Level × Nat} (hg : g ∈ F) (hg1 : g.1 ≠ .zero) (hg2 : c ≤ g.2) (φ : Name → Nat) :
    evalFlat φ (F.filter fun e => decide (e.1 ≠ .zero)) = evalFlat φ F := by
  refine eq_of_le_iff fun n => ?_
  rw [evalFlat_le_iff, evalFlat_le_iff]
  constructor
  · intro H e he
    by_cases hz : e.1 = .zero
    · have h1 := H g (List.mem_filter.mpr ⟨hg, by simpa using hg1⟩)
      have h2 := hc e he hz
      rw [hz]; simp only [eval]; omega
    · exact H e (List.mem_filter.mpr ⟨he, by simpa using hz⟩)
  · exact fun H e he => H e (List.mem_filter.mp he).1

/-- `fl_const`: the largest constant, at least the start. -/
theorem flConstW_ok (n : Nat) : ∀ {fs c c' : Word} {F : List (Level × Nat)}, FlR N m fs F →
    flConstW n m fs c = some c' →
    c.toNat ≤ c'.toNat ∧ ∀ e ∈ F, e.1 = .zero → e.2 ≤ c'.toNat := by
  induction n with
  | zero => intro fs c c' F _ h; simp [flConstW.eq_1] at h
  | succ n ih =>
    intro fs c c' F hf h
    rw [flConstW.eq_2] at h
    cases hf with
    | nil =>
      simp only [↓reduceIte, Option.some.injEq] at h; subst h
      exact ⟨Nat.le_refl _, by simp⟩
    | @cons p b k nx B F hc hB hk hF =>
      obtain ⟨f1, f2, f3⟩ := hc.fields
      simp only [hc.1, ↓reduceIte, f1, f2, f3, flConstW.j1.eq_def] at h
      by_cases hz : lvG m b = 0 ∧ c < k
      · rw [ite_eq_left hz] at h
        obtain ⟨h1, h2⟩ := ih hF h
        have := (off_lt).mp hz.2
        refine ⟨by omega, ?_⟩
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨fun _ => h1, h2⟩
      · rw [ite_eq_right hz] at h
        obtain ⟨h1, h2⟩ := ih hF h
        refine ⟨h1, ?_⟩
        simp only [List.mem_cons, forall_eq_or_imp]
        refine ⟨fun e => ?_, h2⟩
        have hb0 := (lvR_g0 hB).mpr e
        have : ¬ c < k := fun h' => hz ⟨hb0, h'⟩
        rw [off_lt] at this; omega

/-- `fl_above`: a non-constant piece of at least the offset. -/
theorem flAboveW_ok (n : Nat) : ∀ {fs c z : Word} {F : List (Level × Nat)}, FlR N m fs F →
    flAboveW n m fs c = some z → z ≠ 0 → ∃ e ∈ F, e.1 ≠ .zero ∧ c.toNat ≤ e.2 := by
  induction n with
  | zero => intro fs c z F _ h; simp [flAboveW.eq_1] at h
  | succ n ih =>
    intro fs c z F hf h hz
    rw [flAboveW.eq_2] at h
    cases hf with
    | nil => simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact absurd rfl hz
    | @cons p b k nx B F hc hB hk hF =>
      obtain ⟨f1, f2, f3⟩ := hc.fields
      simp only [hc.1, ↓reduceIte, f1, f2, f3] at h
      by_cases ha : lvG m b ≠ 0 ∧ c ≤ k
      · refine ⟨(B, k.toNat), List.mem_cons_self .., fun e => ha.1 ((lvR_g0 hB).mpr e), ?_⟩
        exact UInt64.le_iff_toNat_le.mp ha.2
      · rw [ite_eq_right ha] at h
        obtain ⟨e, he, h1, h2⟩ := ih hF h hz
        exact ⟨e, List.mem_cons_of_mem _ he, h1, h2⟩

/-- `fl_drop`: the non-constant pieces. -/
theorem flDropW_ok (n : Nat) : ∀ {m m' : Mem} {fs r : Word} {F : List (Level × Nat)},
    FlR N m fs F → flDropW n m fs = some (r, m') →
    HeapExt m m' ∧ FlR N m' r (F.filter fun e => decide (e.1 ≠ .zero)) := by
  induction n with
  | zero => intro m m' fs r F _ h; simp [flDropW.eq_1] at h
  | succ n ih =>
    intro m m' fs r F hf h
    rw [flDropW.eq_2] at h
    cases hf with
    | nil =>
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨HeapExt.refl _, by simpa using FlR.nil⟩
    | @cons p b k nx B F hc hB hk hF =>
      obtain ⟨f1, f2, f3⟩ := hc.fields
      simp only [hc.1, ↓reduceIte, f1, f2, f3] at h
      obtain ⟨x, m₁, e₁, h⟩ := bindK (flDropW.k_fl_drop.none ..) h
      rw [flDropW.k_fl_drop.eq_def] at h; dsimp only at h
      obtain ⟨he₁, hx⟩ := ih hF e₁
      have hB₁ := hB.mono he₁
      by_cases hz : lvG m₁ b = 0
      · rw [ite_eq_left hz, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := (lvR_g0 hB₁).mp hz
        refine ⟨he₁, ?_⟩
        rw [List.filter_cons]; simpa [this] using hx
      · rw [ite_eq_right hz] at h
        obtain ⟨he₂, hc'⟩ := cell_mk h
        have := fun e => hz ((lvR_g0 hB₁).mpr e)
        refine ⟨he₁.trans he₂, ?_⟩
        rw [List.filter_cons, ite_eq_left (by simpa using this)]
        exact .cons hc' (hB₁.mono he₂) hk (hx.mono he₂)

/-- `fl_add1`: every offset `+ 1`. -/
theorem flAdd1W_ok (n : Nat) : ∀ {m m' : Mem} {fs r : Word} {F : List (Level × Nat)},
    FlR N m fs F → flAdd1W n m fs = some (r, m') →
    HeapExt m m' ∧ FlR N m' r (F.map fun e => (e.1, e.2 + 1)) := by
  induction n with
  | zero => intro m m' fs r F _ h; simp [flAdd1W.eq_1] at h
  | succ n ih =>
    intro m m' fs r F hf h
    rw [flAdd1W.eq_2] at h
    cases hf with
    | nil =>
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨HeapExt.refl _, .nil⟩
    | @cons p b k nx B F hc hB hk hF =>
      obtain ⟨f1, f2, f3⟩ := hc.fields
      simp only [hc.1, ↓reduceIte, f1, f2, f3] at h
      by_cases h62 : k >>> 62 = 0
      · rw [ite_eq_right (by simpa using h62)] at h
        obtain ⟨x, m₁, e₁, h⟩ := bindK (flAdd1W.k_fl_add1.none ..) h
        rw [flAdd1W.k_fl_add1.eq_def] at h; dsimp only at h
        obtain ⟨he₁, hx⟩ := ih hF e₁
        obtain ⟨he₂, hc'⟩ := cell_mk h
        obtain ⟨e1, hk1⟩ := succ_off h62
        refine ⟨he₁.trans he₂, ?_⟩
        have := FlR.cons hc' ((hB.mono he₁).mono he₂) hk1 (hx.mono he₂)
        rw [e1] at this
        simpa using this
      · rw [ite_eq_left (by simpa using h62)] at h; cases h

/-! ## The operations -/

/-- **`fl_ins` is `flatIns`, up to the order.** -/
@[refines_part ConLeche.Level.flatIns "value"]
theorem flInsW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {b k fs r : Word} {B : Level}
    {F : List (Level × Nat)}, LvR N m b B → k.toNat ≤ 2 ^ 62 → FlR N m fs F →
    flInsW n m b k fs = some (r, m') → HeapExt m m' ∧ ∃ F', FlR N m' r F' ∧
      ∀ φ, evalFlat φ F' = max (eval φ B + k.toNat) (evalFlat φ F) := by
  induction n with
  | zero => intro m m' b k fs r B F _ _ _ h; simp [flInsW.eq_1] at h
  | succ n ih =>
    intro m m' b k fs r B F hb hk hf h
    rw [flInsW.eq_2] at h
    cases hf with
    | nil =>
      simp only [↓reduceIte] at h
      obtain ⟨he, hc⟩ := cell_mk h
      exact ⟨he, [(B, k.toNat)], .cons hc (hb.mono he) hk .nil, fun φ => by simp [evalFlat]⟩
    | @cons p c ck nx C F hc hC hck hF =>
      obtain ⟨f1, f2, f3⟩ := hc.fields
      simp only [hc.1, ↓reduceIte, f1, f2, f3] at h
      obtain ⟨z, e, h⟩ := bindR (flInsW.k_lv_eq.none ..) h
      have hz := lvEq_ne hN n hb hC e
      rw [flInsW.k_lv_eq.eq_def] at h; dsimp only at h
      by_cases z0 : z ≠ 0
      · have hBC := hz.mp z0
        subst hBC
        rw [ite_eq_left z0] at h
        by_cases hlt : ck < k
        · rw [ite_eq_left hlt] at h
          obtain ⟨he, hc'⟩ := cell_mk h
          refine ⟨he, (B, k.toNat) :: F, .cons hc' (hC.mono he) hk (hF.mono he), fun φ => ?_⟩
          rw [off_lt] at hlt; simp only [evalFlat]; omega
        · rw [ite_eq_right hlt, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨HeapExt.refl _, _, .cons hc hC hck hF, fun φ => ?_⟩
          rw [off_lt] at hlt; simp only [evalFlat]; omega
      · rw [ite_eq_right z0] at h
        by_cases hlt : b < c
        · rw [ite_eq_left hlt] at h
          obtain ⟨he, hc'⟩ := cell_mk h
          exact ⟨he, _, .cons hc' (hb.mono he) hk ((FlR.cons hc hC hck hF).mono he),
            fun φ => by simp only [evalFlat]⟩
        · rw [ite_eq_right hlt] at h
          obtain ⟨x, m₁, e₁, h⟩ := bindK (flInsW.k_fl_ins.none ..) h
          rw [flInsW.k_fl_ins.eq_def] at h; dsimp only at h
          obtain ⟨he₁, F₁, h₁, ev₁⟩ := ih hb hk hF e₁
          obtain ⟨he₂, hc'⟩ := cell_mk h
          refine ⟨he₁.trans he₂, _, .cons hc' ((hC.mono he₁).mono he₂) hck (h₁.mono he₂),
            fun φ => ?_⟩
          simp only [evalFlat, ev₁ φ]; omega

/-- **`fl_union` is `flatUnion`, up to the order.** -/
@[refines_part ConLeche.Level.flatUnion "value"]
theorem flUnionW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {a b r : Word}
    {A B : List (Level × Nat)}, FlR N m a A → FlR N m b B → flUnionW n m a b = some (r, m') →
    HeapExt m m' ∧ ∃ F', FlR N m' r F' ∧
      ∀ φ, evalFlat φ F' = max (evalFlat φ A) (evalFlat φ B) := by
  induction n with
  | zero => intro m m' a b r A B _ _ h; simp [flUnionW.eq_1] at h
  | succ n ih =>
    intro m m' a b r A B ha hb h
    rw [flUnionW.eq_2] at h
    cases hb with
    | nil =>
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨HeapExt.refl _, A, ha, fun φ => by simp [evalFlat]⟩
    | @cons p c k nx C F hc hC hk hF =>
      obtain ⟨f1, f2, f3⟩ := hc.fields
      simp only [hc.1, ↓reduceIte, f1, f2, f3] at h
      obtain ⟨x, m₁, e₁, h⟩ := bindK (flUnionW.k_fl_ins.none ..) h
      rw [flUnionW.k_fl_ins.eq_def] at h; dsimp only at h
      obtain ⟨he₁, F₁, h₁, ev₁⟩ := flInsW_ok hN n hC hk ha e₁
      obtain ⟨he₂, F₂, h₂, ev₂⟩ := ih h₁ (hF.mono he₁) h
      exact ⟨he₁.trans he₂, F₂, h₂, fun φ => by rw [ev₂, ev₁]; simp only [evalFlat]; omega⟩

/-- **`fl_prune` is `flatPrune`, up to the order.** -/
@[refines_part ConLeche.Level.flatPrune "value"]
theorem flPruneW_ok (n : Nat) {fs r : Word} {F : List (Level × Nat)} (hf : FlR N m fs F)
    (h : flPruneW n m fs = some (r, m')) :
    HeapExt m m' ∧ ∃ F', FlR N m' r F' ∧ ∀ φ, evalFlat φ F' = evalFlat φ F := by
  cases n with
  | zero => simp [flPruneW] at h
  | succ n =>
    simp only [flPruneW] at h
    obtain ⟨c, e₁, h⟩ := bindR (flPruneW.k_fl_const.none ..) h
    rw [flPruneW.k_fl_const.eq_def] at h; dsimp only at h
    obtain ⟨z, e₂, h⟩ := bindR (flPruneW.k_fl_above.none ..) h
    rw [flPruneW.k_fl_above.eq_def] at h; dsimp only at h
    by_cases z0 : z = 0
    · rw [ite_eq_left z0, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨HeapExt.refl _, F, hf, fun _ => rfl⟩
    · rw [ite_eq_right z0] at h
      obtain ⟨-, hc⟩ := flConstW_ok n hf e₁
      obtain ⟨g, hg, hg1, hg2⟩ := flAboveW_ok n hf e₂ z0
      obtain ⟨he, hr⟩ := flDropW_ok n hf h
      exact ⟨he, _, hr, evalFlat_drop (fun e he' hz => hc e he' hz) hg hg1 hg2⟩

/-- **`fl_succ` is `flatSucc`.** -/
@[refines_part ConLeche.Level.flatSucc "value"]
theorem flSuccW_ok (n : Nat) {fs r : Word} {F : List (Level × Nat)} (hf : FlR N m fs F)
    (h : flSuccW n m fs = some (r, m')) :
    HeapExt m m' ∧ ∃ F', FlR N m' r F' ∧ ∀ φ, evalFlat φ F' = evalFlat φ F + 1 := by
  cases n with
  | zero => simp [flSuccW] at h
  | succ n =>
    simp only [flSuccW] at h
    by_cases f0 : fs = 0
    · subst f0
      rw [hf.zero]
      rw [ite_eq_left rfl] at h
      obtain ⟨z, m₁, e₁, h⟩ := bindK (flSuccW.k_lh_mk.none ..) h
      rw [flSuccW.k_lh_mk.eq_def] at h; dsimp only at h
      obtain ⟨he₁, hv, -⟩ := lhMkW_ext e₁
      obtain ⟨he₂, hc⟩ := cell_mk h
      refine ⟨he₁.trans he₂, _, .cons hc ((LvR.zero (N := N) hv).mono he₂) (by decide) .nil,
        fun φ => by simp [evalFlat, eval]⟩
    · rw [ite_eq_right f0] at h
      obtain ⟨he, hr⟩ := flAdd1W_ok n hf h
      refine ⟨he, _, hr, fun φ => evalFlat_map_succ φ F ?_⟩
      rintro rfl
      cases hf; exact f0 rfl

/-- **`add_off` is `addOffset`.** -/
@[refines ConLeche.Level.addOffset]
theorem addOffW_ok (n : Nat) : ∀ {m m' : Mem} {b k r : Word} {B : Level}, LvR N m b B →
    addOffW n m b k = some (r, m') → HeapExt m m' ∧ LvR N m' r (addOffset B k.toNat) := by
  induction n with
  | zero => intro m m' b k r B _ h; simp [addOffW.eq_1] at h
  | succ n ih =>
    intro m m' b k r B hb h
    rw [addOffW.eq_2] at h
    by_cases k0 : k = 0
    · subst k0
      rw [ite_eq_left rfl, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨HeapExt.refl _, by simpa [addOffset] using hb⟩
    · rw [ite_eq_right k0] at h
      obtain ⟨x, m₁, e₁, h⟩ := bindK (addOffW.k_add_off.none ..) h
      rw [addOffW.k_add_off.eq_def] at h; dsimp only at h
      obtain ⟨he₁, hx⟩ := ih hb e₁
      obtain ⟨he₂, hr⟩ := mk_succ h hx
      have hk := word_ne0 k0
      have e1 : (k - 1).toNat = k.toNat - 1 :=
        UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)
      refine ⟨he₁.trans he₂, ?_⟩
      obtain ⟨j, hj⟩ : ∃ j, k.toNat = j + 1 := ⟨k.toNat - 1, by omega⟩
      rw [e1, hj] at hr
      rw [hj, addOffset]
      simpa using hr

/-- **`fl_to_level` is `flatToLevel`.** -/
@[refines ConLeche.Level.flatToLevel]
theorem flToLevelW_ok (n : Nat) : ∀ {m m' : Mem} {fs r : Word} {F : List (Level × Nat)},
    FlR N m fs F → flToLevelW n m fs = some (r, m') →
    HeapExt m m' ∧ LvR N m' r (flatToLevel F) := by
  induction n with
  | zero => intro m m' fs r F _ h; simp [flToLevelW.eq_1] at h
  | succ n ih =>
    intro m m' fs r F hf h
    rw [flToLevelW.eq_2] at h
    cases hf with
    | nil =>
      rw [ite_eq_left rfl] at h
      obtain ⟨he, hv, -⟩ := lhMkW_ext h
      exact ⟨he, .zero hv⟩
    | @cons p b k nx B F hc hB hk hF =>
      obtain ⟨f1, f2, f3⟩ := hc.fields
      simp only [hc.1, ↓reduceIte, f1, f2, f3] at h
      obtain ⟨x, m₁, e₁, h⟩ := bindK (flToLevelW.k_add_off.none ..) h
      rw [flToLevelW.k_add_off.eq_def] at h; dsimp only at h
      obtain ⟨he₁, hx⟩ := addOffW_ok n hB e₁
      by_cases hn : nx = 0
      · subst hn
        rw [ite_eq_left rfl, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [hF.zero]
        exact ⟨he₁, by simpa [flatToLevel] using hx⟩
      · rw [ite_eq_right hn] at h
        obtain ⟨y, m₂, e₂, h⟩ := bindK (flToLevelW.k_fl_to_level.none ..) h
        rw [flToLevelW.k_fl_to_level.eq_def] at h; dsimp only at h
        obtain ⟨he₂, hy⟩ := ih (hF.mono he₁) e₂
        obtain ⟨he₃, hr⟩ := mk_max h (hx.mono he₂) hy
        refine ⟨(he₁.trans he₂).trans he₃, ?_⟩
        cases F with
        | nil => cases hF; exact absurd rfl hn
        | cons f F => exact hr

/-- **`fl_any_off`: a piece with an offset.** -/
@[refines_part ConLeche.Level.flat "any offset"]
theorem flAnyOffW_ok (n : Nat) : ∀ {fs z : Word} {F : List (Level × Nat)}, FlR N m fs F →
    flAnyOffW n m fs = some z → z = b2w (F.any fun e => e.2 != 0) := by
  induction n with
  | zero => intro fs z F _ h; simp [flAnyOffW.eq_1] at h
  | succ n ih =>
    intro fs z F hf h
    rw [flAnyOffW.eq_2] at h
    cases hf with
    | nil => simp only [↓reduceIte, Option.some.injEq] at h; subst h; rfl
    | @cons p b k nx B F hc hB hk hF =>
      obtain ⟨-, f2, f3⟩ := hc.fields
      simp only [hc.1, ↓reduceIte, f2, f3] at h
      by_cases k0 : k = 0
      · subst k0
        rw [ite_eq_right (by simp)] at h
        rw [ih hF h]; simp
      · rw [ite_eq_left k0, Option.some.injEq] at h; subst h
        simp [word_ne0 k0, b2w]

/-- **`fl_beq` is sound for the list equality.** -/
@[refines_part ConLeche.Level.flat "=="]
theorem flBeqW_ok (hN : NameRel N) (n : Nat) : ∀ {a b z : Word} {A B : List (Level × Nat)},
    FlR N m a A → FlR N m b B → flBeqW n m a b = some z → z ≠ 0 → A = B := by
  induction n with
  | zero => intro a b z A B _ _ h; simp [flBeqW.eq_1] at h
  | succ n ih =>
    intro a b z A B ha hb h hz
    rw [flBeqW.eq_2] at h
    cases ha with
    | nil =>
      rw [ite_eq_left rfl, Option.some.injEq] at h; subst h
      by_cases b0 : b = 0
      · subst b0; rw [hb.zero]
      · simp [b0] at hz
    | @cons p ba ka na BA A hca hBA hka hA =>
      cases hb with
      | nil => simp [hca.1] at h; subst h; exact absurd rfl hz
      | @cons q bb kb nb BB B hcb hBB hkb hB =>
        obtain ⟨f1, f2, f3⟩ := hca.fields
        obtain ⟨g1, g2, g3⟩ := hcb.fields
        simp only [hca.1, hcb.1, ↓reduceIte, f1, f2, f3, g1, g2, g3] at h
        by_cases hk : ka ≠ kb
        · rw [ite_eq_left hk, Option.some.injEq] at h; subst h; exact absurd rfl hz
        · rw [ite_eq_right hk] at h
          simp only [ne_eq, Decidable.not_not] at hk; subst hk
          obtain ⟨z', e, h⟩ := bindR (flBeqW.k_lv_eq.none ..) h
          rw [flBeqW.k_lv_eq.eq_def] at h; dsimp only at h
          by_cases z0 : z' = 0
          · rw [ite_eq_left z0, Option.some.injEq] at h; subst h; exact absurd rfl hz
          · rw [ite_eq_right z0] at h
            rw [(lvEq_ne hN n hBA hBB e).mp z0, ih hA hB h hz]

/-- **`flat` is exact: the flat list of a level is the level everywhere.** -/
@[refines_part ConLeche.Level.flat "value"]
theorem flatW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {l r : Word} {L : Level},
    LvR N m l L → flatW n m l = some (r, m') →
    HeapExt m m' ∧ ∃ F, FlR N m' r F ∧ ∀ φ, evalFlat φ F = eval φ L := by
  induction n with
  | zero => intro m m' l r L _ h; simp [flatW.eq_1] at h
  | succ n ih =>
    intro m m' l r L hl h
    rw [flatW.eq_2] at h
    cases hl with
    | zero hv =>
      rw [ite_eq_left (lv_fields hv).1, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨HeapExt.refl _, [], .nil, fun φ => rfl⟩
    | @param _ a _ X hv hx =>
      obtain ⟨g1, -, -⟩ := lv_fields hv
      simp only [g1] at h; simp at h
      obtain ⟨he, hc⟩ := cell_mk h
      exact ⟨he, _, .cons hc ((LvR.param hv hx).mono he) (by decide) .nil,
        fun φ => by simp [evalFlat, eval]⟩
    | @succ _ a L hv ha =>
      obtain ⟨g1, a1, -⟩ := lv_fields hv
      simp only [g1, a1] at h; simp at h
      obtain ⟨x, m₁, e₁, h⟩ := bindK (flatW.k_flat.none ..) h
      rw [flatW.k_flat.eq_def] at h; dsimp only at h
      obtain ⟨he₁, F₁, h₁, ev₁⟩ := ih ha e₁
      obtain ⟨he₂, F₂, h₂, ev₂⟩ := flSuccW_ok n h₁ h
      exact ⟨he₁.trans he₂, F₂, h₂, fun φ => by rw [ev₂, ev₁]; rfl⟩
    | @max _ a b A B hv ha hb =>
      obtain ⟨g1, a1, b1⟩ := lv_fields hv
      simp only [g1, a1, b1] at h; simp at h
      obtain ⟨z, e, h⟩ := bindR (flatW.k_lv_eq.none ..) h
      rw [flatW.k_lv_eq.eq_def] at h; dsimp only at h
      by_cases z0 : z ≠ 0
      · rw [ite_eq_left z0] at h
        have hAB := (lvEq_ne hN n ha hb e).mp z0
        subst hAB
        obtain ⟨he, F, hF, ev⟩ := ih ha h
        exact ⟨he, F, hF, fun φ => by rw [ev]; simp [eval]⟩
      · rw [ite_eq_right z0] at h
        obtain ⟨x, m₁, e₁, h⟩ := bindK (flatW.k_flat_2.none ..) h
        rw [flatW.k_flat_2.eq_def] at h; dsimp only at h
        obtain ⟨y, m₂, e₂, h⟩ := bindK (flatW.k_flat_3.none ..) h
        rw [flatW.k_flat_3.eq_def] at h; dsimp only at h
        obtain ⟨u, m₃, e₃, h⟩ := bindK (flatW.k_fl_union.none ..) h
        rw [flatW.k_fl_union.eq_def] at h; dsimp only at h
        obtain ⟨he₁, F₁, h₁, ev₁⟩ := ih ha e₁
        obtain ⟨he₂, F₂, h₂, ev₂⟩ := ih (hb.mono he₁) e₂
        obtain ⟨he₃, F₃, h₃, ev₃⟩ := flUnionW_ok hN n (h₁.mono he₂) h₂ e₃
        obtain ⟨he₄, F₄, h₄, ev₄⟩ := flPruneW_ok n h₃ h
        exact ⟨((he₁.trans he₂).trans he₃).trans he₄, F₄, h₄,
          fun φ => by rw [ev₄, ev₃, ev₁, ev₂]; rfl⟩
    | @imax _ a b A B hv ha hb =>
      obtain ⟨g1, a1, b1⟩ := lv_fields hv
      simp only [g1, a1, b1] at h; simp at h
      obtain ⟨y, m₁, e₁, h⟩ := bindK (flatW.k_flat_4.none ..) h
      rw [flatW.k_flat_4.eq_def] at h; dsimp only at h
      obtain ⟨he₁, Fb, hFb, evb⟩ := ih hb e₁
      obtain ⟨z, e₂, h⟩ := bindR (flatW.k_fl_any_off.none ..) h
      rw [flatW.k_fl_any_off.eq_def] at h; dsimp only at h
      have hz := flAnyOffW_ok n hFb e₂
      by_cases z0 : z ≠ 0
      · rw [ite_eq_left z0] at h
        obtain ⟨x, m₂, e₃, h⟩ := bindK (flatW.k_flat_5.none ..) h
        rw [flatW.k_flat_5.eq_def] at h; dsimp only at h
        obtain ⟨u, m₃, e₄, h⟩ := bindK (flatW.k_fl_union.none ..) h
        rw [flatW.k_fl_union.eq_def] at h; dsimp only at h
        obtain ⟨he₂, Fa, hFa, eva⟩ := ih (ha.mono he₁) e₃
        obtain ⟨he₃, F₃, h₃, ev₃⟩ := flUnionW_ok hN n hFa (hFb.mono he₂) e₄
        obtain ⟨he₄, F₄, h₄, ev₄⟩ := flPruneW_ok n h₃ h
        have hany : (Fb.any fun e => e.2 != 0) = true := by
          revert hz z0; cases (Fb.any fun e => e.2 != 0) <;> simp [b2w]
        obtain ⟨e, he, hk⟩ := List.any_eq_true.mp hany
        refine ⟨((he₁.trans he₂).trans he₃).trans he₄, F₄, h₄, fun φ => ?_⟩
        have hle : eval φ e.1 + e.2 ≤ evalFlat φ Fb := le_evalFlat_of_mem he
        simp only [bne_iff_ne, ne_eq] at hk
        rw [ev₄, ev₃, eva, evb]
        rw [evb] at hle
        simp only [eval]
        rw [ite_eq_right (by omega)]
      · rw [ite_eq_right z0] at h
        simp only [ne_eq, Decidable.not_not] at z0
        by_cases y0 : y = 0
        · subst y0
          rw [ite_eq_left rfl, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [hFb.zero] at evb
          exact ⟨he₁, [], .nil, fun φ => by simp [eval, ← evb φ, evalFlat]⟩
        · rw [ite_eq_right y0] at h
          obtain ⟨x, m₂, e₃, h⟩ := bindK (flatW.k_flat_6.none ..) h
          rw [flatW.k_flat_6.eq_def] at h; dsimp only at h
          obtain ⟨he₂, Fa, hFa, eva⟩ := ih (ha.mono he₁) e₃
          by_cases x0 : x = 0
          · subst x0
            rw [ite_eq_left rfl, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            rw [hFa.zero] at eva
            refine ⟨he₁.trans he₂, Fb, hFb.mono he₂, fun φ => ?_⟩
            have := eva φ
            simp only [evalFlat] at this
            simp only [eval, ← this, evb φ]; split <;> omega
          · rw [ite_eq_right x0] at h
            obtain ⟨w, e₄, h⟩ := bindR (flatW.k_fl_beq.none ..) h
            rw [flatW.k_fl_beq.eq_def] at h; dsimp only at h
            by_cases w0 : w ≠ 0
            · rw [ite_eq_left w0, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hab := flBeqW_ok hN n hFa (hFb.mono he₂) e₄ w0
              subst hab
              refine ⟨he₁.trans he₂, Fa, hFa, fun φ => ?_⟩
              simp only [eval, ← eva φ, ← evb φ]; split <;> omega
            · rw [ite_eq_right w0] at h
              obtain ⟨u, m₃, e₅, h⟩ := bindK (flatW.k_fl_to_level.none ..) h
              rw [flatW.k_fl_to_level.eq_def] at h; dsimp only at h
              obtain ⟨v, m₄, e₆, h⟩ := bindK (flatW.k_fl_to_level_2.none ..) h
              rw [flatW.k_fl_to_level_2.eq_def] at h; dsimp only at h
              obtain ⟨w', m₅, e₇, h⟩ := bindK (flatW.k_lh_mk.none ..) h
              rw [flatW.k_lh_mk.eq_def] at h; dsimp only at h
              obtain ⟨he₃, hu⟩ := flToLevelW_ok n hFa e₅
              obtain ⟨he₄, hv'⟩ := flToLevelW_ok n ((hFb.mono he₂).mono he₃) e₆
              obtain ⟨he₅, hw⟩ := mk_imax e₇ (hu.mono he₄) hv'
              obtain ⟨he₆, hc⟩ := cell_mk h
              refine ⟨((((he₁.trans he₂).trans he₃).trans he₄).trans he₅).trans he₆, _,
                .cons hc (hw.mono he₆) (by decide) .nil, fun φ => ?_⟩
              simp only [evalFlat, eval, eval_flatToLevel, eva, evb]
              simp

/-- `sv_k`: the number of `succ`s. -/
theorem svKW_ok (n : Nat) : ∀ {l k : Word} {L : Level}, LvR N m l L →
    svKW n m l = some k → k.toNat = (simpleView L).2 := by
  induction n with
  | zero => intro l k L _ h; simp [svKW.eq_1] at h
  | succ n ih =>
    intro l k L hl h
    rw [svKW.eq_2] at h
    cases hl with
    | zero hv =>
      rw [ite_eq_left (by rw [(lv_fields hv).1]; simp), Option.some.injEq] at h; subst h; rfl
    | param hv _ =>
      rw [ite_eq_left (by rw [(lv_fields hv).1]; simp), Option.some.injEq] at h; subst h; rfl
    | max hv _ _ =>
      rw [ite_eq_left (by rw [(lv_fields hv).1]; simp), Option.some.injEq] at h; subst h; rfl
    | imax hv _ _ =>
      rw [ite_eq_left (by rw [(lv_fields hv).1]; simp), Option.some.injEq] at h; subst h; rfl
    | succ hv ha =>
      obtain ⟨g1, a1, -⟩ := lv_fields hv
      rw [ite_eq_right (by rw [g1]; simp), a1] at h
      obtain ⟨k', e, h⟩ := bindR (svKW.k_sv_k.none ..) h
      rw [svKW.k_sv_k.eq_def] at h; dsimp only at h
      have ih' := ih ha e
      by_cases h62 : k' >>> 62 = 0
      · rw [ite_eq_right (by simpa using h62), Option.some.injEq] at h; subst h
        rw [(succ_off h62).1, ih']; simp [simpleView]
      · rw [ite_eq_left (by simpa using h62)] at h; cases h

/-- `sv_base`: the base under the `succ`s, a parameter exactly when `simpleView` has one. -/
theorem svBaseW_ok (n : Nat) : ∀ {l bl : Word} {L : Level}, LvR N m l L → isSimple L = true →
    svBaseW n m l = some bl →
    (∀ X, (simpleView L).1 = some X → ∃ a b, lvNodeW m bl = [4, a, b] ∧ N a X) ∧
      ((simpleView L).1 = none → lvG m bl ≠ 4) := by
  induction n with
  | zero => intro l bl L _ _ h; simp [svBaseW.eq_1] at h
  | succ n ih =>
    intro l bl L hl hs h
    rw [svBaseW.eq_2] at h
    cases hl with
    | zero hv =>
      rw [ite_eq_left (by rw [(lv_fields hv).1]; simp), Option.some.injEq] at h; subst h
      exact ⟨by simp [simpleView], fun _ => by rw [(lv_fields hv).1]; simp⟩
    | param hv hx =>
      rw [ite_eq_left (by rw [(lv_fields hv).1]; simp), Option.some.injEq] at h; subst h
      exact ⟨fun X e => by
          simp only [simpleView, Option.some.injEq] at e; subst e; exact ⟨_, _, hv, hx⟩,
        by simp [simpleView]⟩
    | max _ _ _ => simp [isSimple] at hs
    | imax _ _ _ => simp [isSimple] at hs
    | succ hv ha =>
      obtain ⟨g1, a1, -⟩ := lv_fields hv
      rw [ite_eq_right (by rw [g1]; simp), a1] at h
      simp only [isSimple] at hs
      have := ih ha hs h
      simpa [simpleView] using this

/-- `fl_any_le`: the piece `e + k` is below a piece of `bs`. -/
theorem flAnyLeW_ok (hN : NameRel N) (n : Nat) : ∀ {e k bs z : Word} {E : Level}
    {B : List (Level × Nat)}, LvR N m e E → FlR N m bs B → flAnyLeW n m e k bs = some z → z ≠ 0 →
    ∀ φ, eval φ E + k.toNat ≤ evalFlat φ B := by
  induction n with
  | zero => intro e k bs z E B _ _ h; simp [flAnyLeW.eq_1] at h
  | succ n ih =>
    intro e k bs z E B he hb h hz φ
    rw [flAnyLeW.eq_2] at h
    cases hb with
    | nil => simp only [↓reduceIte, Option.some.injEq] at h; subst h; exact absurd rfl hz
    | @cons p c ck nx C B hc hC hck hB =>
      obtain ⟨f1, f2, f3⟩ := hc.fields
      simp only [hc.1, ↓reduceIte, f1, f2, f3, flAnyLeW.j1.eq_def] at h
      have rest : flAnyLeW n m e k nx = some z →
          eval φ E + k.toNat ≤ evalFlat φ ((C, ck.toNat) :: B) :=
        fun h' => by have := ih he hB h' hz φ; simp only [evalFlat]; omega
      by_cases hle : k ≤ ck
      · rw [ite_eq_left hle] at h
        have hle' := UInt64.le_iff_toNat_le.mp hle
        have hC' : eval φ C + ck.toNat ≤ evalFlat φ ((C, ck.toNat) :: B) := by
          simp only [evalFlat]; omega
        by_cases g0 : lvG m e = 0
        · rw [(lvR_g0 he).mp g0]; simp only [eval]; omega
        · rw [ite_eq_right g0] at h
          obtain ⟨y, e₁, h⟩ := bindR (flAnyLeW.k_lv_eq.none ..) h
          rw [flAnyLeW.k_lv_eq.eq_def] at h; dsimp only at h
          by_cases y0 : y ≠ 0
          · rw [(lvEq_ne hN n he hC e₁).mp y0]; omega
          · rw [ite_eq_right y0, flAnyLeW.j1.eq_def] at h; exact rest h
      · rw [ite_eq_right hle] at h; exact rest h

/-- **`fl_le` is sound: `flatLe`'s soundness.** -/
@[refines_part ConLeche.Level.flatLe "sound"]
theorem flLeW_ok (hN : NameRel N) (n : Nat) : ∀ {a b z : Word} {A B : List (Level × Nat)},
    FlR N m a A → FlR N m b B → flLeW n m a b = some z → z ≠ 0 →
      ∀ φ, evalFlat φ A ≤ evalFlat φ B := by
  induction n with
  | zero => intro a b z A B _ _ h; simp [flLeW.eq_1] at h
  | succ n ih =>
    intro a b z A B ha hb h hz φ
    rw [flLeW.eq_2] at h
    cases ha with
    | nil => simp [evalFlat]
    | @cons p e k nx E A hc hE hk hA =>
      obtain ⟨f1, f2, f3⟩ := hc.fields
      simp only [hc.1, ↓reduceIte, f1, f2, f3] at h
      obtain ⟨y, e₁, h⟩ := bindR (flLeW.k_fl_any_le.none ..) h
      rw [flLeW.k_fl_any_le.eq_def] at h; dsimp only at h
      by_cases y0 : y = 0
      · rw [ite_eq_left y0, Option.some.injEq] at h; subst h; exact absurd rfl hz
      · rw [ite_eq_right y0] at h
        have h1 := flAnyLeW_ok hN n hE hb e₁ y0 φ
        have h2 := ih hA hb h hz φ
        simp only [evalFlat]; omega

/-! ## Simple levels -/

/-- **`is_simple` is `isSimple`.** -/
@[refines ConLeche.Level.isSimple]
theorem isSimpleW_ok (n : Nat) : ∀ {l z : Word} {L : Level}, LvR N m l L →
    isSimpleW n m l = some z → z = b2w (isSimple L) := by
  induction n with
  | zero => intro l z L _ h; simp [isSimpleW.eq_1] at h
  | succ n ih =>
    intro l z L hl h
    rw [isSimpleW.eq_2] at h
    cases hl with
    | zero hv =>
      rw [ite_eq_left (.inl (lv_fields hv).1), Option.some.injEq] at h; subst h; rfl
    | param hv _ =>
      rw [ite_eq_left (.inr (lv_fields hv).1), Option.some.injEq] at h; subst h; rfl
    | succ hv ha =>
      obtain ⟨g1, a1, -⟩ := lv_fields hv
      simp only [g1, a1] at h; simp at h
      rw [ih ha h]; rfl
    | max hv _ _ =>
      obtain ⟨g1, -, -⟩ := lv_fields hv
      simp only [g1] at h; simp at h; subst h; rfl
    | imax hv _ _ =>
      obtain ⟨g1, -, -⟩ := lv_fields hv
      simp only [g1] at h; simp at h; subst h; rfl

/-- **`simple_le` is `simpleLe`** (on simple levels). -/
@[refines ConLeche.Level.simpleLe]
theorem simpleLeW_ok (hN : NameRel N) (n : Nat) {l r z : Word} {L R : Level}
    (hl : LvR N m l L) (hr : LvR N m r R) (hsl : isSimple L = true) (hsr : isSimple R = true)
    (h : simpleLeW n m l r = some z) : z = b2w (simpleLe L R) := by
  cases n with
  | zero => simp [simpleLeW] at h
  | succ n =>
    simp only [simpleLeW] at h
    obtain ⟨bl, e₁, h⟩ := bindR (simpleLeW.k_sv_base.none ..) h
    rw [simpleLeW.k_sv_base.eq_def] at h; dsimp only at h
    obtain ⟨kl, e₂, h⟩ := bindR (simpleLeW.k_sv_k.none ..) h
    rw [simpleLeW.k_sv_k.eq_def] at h; dsimp only at h
    obtain ⟨br, e₃, h⟩ := bindR (simpleLeW.k_sv_base_2.none ..) h
    rw [simpleLeW.k_sv_base_2.eq_def] at h; dsimp only at h
    obtain ⟨kr, e₄, h⟩ := bindR (simpleLeW.k_sv_k_2.none ..) h
    rw [simpleLeW.k_sv_k_2.eq_def] at h; dsimp only at h
    have hkl := svKW_ok n hl e₂
    have hkr := svKW_ok n hr e₄
    obtain ⟨bS1, bN1⟩ := svBaseW_ok n hl hsl e₁
    obtain ⟨bS2, bN2⟩ := svBaseW_ok n hr hsr e₃
    have hle : (if kl ≤ kr then (1 : Word) else 0) =
        b2w (decide ((simpleView L).2 ≤ (simpleView R).2)) := by
      rw [← hkl, ← hkr]
      by_cases c : kl ≤ kr
      · simp [c, b2w, UInt64.le_iff_toNat_le.mp c]
      · simp [c, b2w]; rw [UInt64.le_iff_toNat_le] at c; omega
    unfold simpleLe
    rcases hL : simpleView L with ⟨_ | X, k1⟩ <;> rcases hR : simpleView R with ⟨_ | Y, k2⟩ <;>
      rw [hL, hR] at hle <;> simp only [hL, hR] at bS1 bN1 bS2 bN2
    · rw [ite_eq_left (bN1 trivial), Option.some.injEq] at h; rw [← h, hle]
    · rw [ite_eq_left (bN1 trivial), Option.some.injEq] at h; rw [← h, hle]
    · obtain ⟨a, b, hv, -⟩ := bS1 X rfl
      rw [ite_eq_right (by rw [(lv_fields hv).1]; simp), ite_eq_left (.inl (bN2 trivial)),
        Option.some.injEq] at h
      rw [← h]; rfl
    · obtain ⟨a, b, hv, hx⟩ := bS1 X rfl
      obtain ⟨a', b', hv', hy⟩ := bS2 Y rfl
      obtain ⟨g1, a1, -⟩ := lv_fields hv
      obtain ⟨g2, a2, -⟩ := lv_fields hv'
      rw [ite_eq_right (by rw [g1]; simp)] at h
      simp only [g2, a1, a2, ne_eq, not_true_eq_false, false_or] at h
      by_cases e : a = a'
      · subst e
        have hXY := (name_beq hN hx hy).1 rfl
        subst hXY
        rw [ite_eq_right (by simp), Option.some.injEq] at h
        rw [← h, hle]; simp
      · rw [ite_eq_left e, Option.some.injEq] at h
        have : X ≠ Y := fun h' => e ((name_beq hN hx hy).2 h')
        rw [← h]; simp [this, b2w]

end L.Arena
