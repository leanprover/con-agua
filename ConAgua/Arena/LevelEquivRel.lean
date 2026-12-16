module

public import ConAgua.Arena.LevelEquiv
public import ConAgua.Arena.LevelNormRel
import ConAgua.Census.Attr

@[expose] public section

/-!
# `lv_leq_top`, `lv_equiv`, `lv_equivs` are `leq`, `isEquiv`, `isEquivList`

Under the decoder `LvR` (and `LvsR` for the lists in `POOL`): structural equality by `lvEqW_ok`,
the normal forms by `normW_ok` from the empty guard, offset and piece list, their domination by
`pallW_ok` (`LevelNormRel.lean`). The answers are `b2w` of con-leche's.
-/


namespace L.Arena

open ConLeche ConLeche.Level

variable {N : Word → Name → Prop}

theorem lvEq_b2w (hN : NameRel N) (n : Nat) {m : Mem} {l r x : Word} {L R : Level}
    (hl : LvR N m l L) (hr : LvR N m r R) (h : lvEqW n m l r = some x) :
    x = b2w (L == R) := by
  rw [lvEqW_ok hN n _ _ _ _ _ hl hr h]
  simp only [Level.beq, b2w]
  by_cases e : L = R <;> simp [e]

/-- The normal form of a related pointer, from the empty guard, offset and list. -/
theorem norm_ok (hN : NameRel N) (n : Nat) {m m' : Mem} {l r : Word} {L : Level}
    (hl : LvR N m l L) (h : normW n m l 0 0 0 = some (r, m')) :
    HeapExt m m' ∧ PsR N m' r (norm L) :=
  normW_ok hN n _ _ _ _ _ _ _ _ _ _ hl .nil (by decide) .nil h

/-- **`lv_leq_top` is `leq`.** -/
@[refines ConLeche.Level.leq]
theorem leqTopW_ok (hN : NameRel N) (n : Nat) (m m' : Mem) (l r x : Word) (L R : Level)
    (hl : LvR N m l L) (hr : LvR N m r R) (h : leqTopW n m l r = some (x, m')) :
    HeapExt m m' ∧ x = b2w (Level.leq L R) := by
  cases n with
  | zero => simp [leqTopW] at h
  | succ n =>
    rw [leqTopW.arm1] at h
    obtain ⟨z, e₀, h⟩ := bindR (leqTopW.k_lv_eq.none ..) h
    have hz := lvEq_b2w hN n hl hr e₀
    rw [leqTopW.k_lv_eq.eq_2] at h
    by_cases z0 : z = 0
    · simp only [z0, ne_eq, not_true_eq_false, ↓reduceIte] at h
      have hb : (L == R) = false := by subst z0; revert hz; cases (L == R) <;> simp [b2w]
      obtain ⟨a, m₁, e₁, h⟩ := bindK (leqTopW.k_lv_norm.none ..) h
      rw [leqTopW.k_lv_norm.arm1] at h
      obtain ⟨b, m₂, e₂, h⟩ := bindK (leqTopW.k_lv_norm_2.none ..) h
      rw [leqTopW.k_lv_norm_2.arm1] at h
      obtain ⟨w, e₃, h⟩ := bindR (leqTopW.k_pc_all.none ..) h
      rw [leqTopW.k_pc_all.arm1] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨he₁, ha⟩ := norm_ok hN n hl e₁
      obtain ⟨he₂, hb'⟩ := norm_ok hN n (hr.mono he₁) e₂
      refine ⟨he₁.trans he₂, ?_⟩
      rw [pallW_ok hN n _ _ _ _ _ (ha.mono he₂) hb' e₃]
      simp [Level.leq, hb]
    · simp only [ne_eq, z0, not_false_eq_true, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hb : (L == R) = true := by revert hz z0; cases (L == R) <;> simp [b2w]
      exact ⟨HeapExt.refl _, by simp [Level.leq, hb, b2w]⟩

/-- **`lv_equiv` is `isEquiv`.** -/
@[refines ConLeche.Level.isEquiv]
theorem equivW_ok (hN : NameRel N) (n : Nat) (m m' : Mem) (l r x : Word) (L R : Level)
    (hl : LvR N m l L) (hr : LvR N m r R) (h : equivW n m l r = some (x, m')) :
    HeapExt m m' ∧ x = b2w (Level.isEquiv L R) := by
  cases n with
  | zero => simp [equivW] at h
  | succ n =>
    rw [equivW.arm1] at h
    obtain ⟨z, e₀, h⟩ := bindR (equivW.k_lv_eq.none ..) h
    have hz := lvEq_b2w hN n hl hr e₀
    rw [equivW.k_lv_eq.eq_2] at h
    by_cases z0 : z = 0
    · simp only [z0, ne_eq, not_true_eq_false, ↓reduceIte] at h
      have hb : (L == R) = false := by subst z0; revert hz; cases (L == R) <;> simp [b2w]
      obtain ⟨a, m₁, e₁, h⟩ := bindK (equivW.k_lv_norm.none ..) h
      rw [equivW.k_lv_norm.arm1] at h
      obtain ⟨b, m₂, e₂, h⟩ := bindK (equivW.k_lv_norm_2.none ..) h
      rw [equivW.k_lv_norm_2.arm1] at h
      obtain ⟨w, e₃, h⟩ := bindR (equivW.k_pc_all.none ..) h
      obtain ⟨he₁, ha⟩ := norm_ok hN n hl e₁
      obtain ⟨he₂, hb'⟩ := norm_ok hN n (hr.mono he₁) e₂
      have hw := pallW_ok hN n _ _ _ _ _ (ha.mono he₂) hb' e₃
      rw [equivW.k_pc_all.eq_2] at h
      by_cases w0 : w = 0
      · simp only [w0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have : normLe (norm L) (norm R) = false := by
          subst w0; revert hw; cases normLe (norm L) (norm R) <;> simp [b2w]
        exact ⟨he₁.trans he₂, by simp [Level.isEquiv, hb, this, b2w]⟩
      · simp only [w0, ↓reduceIte] at h
        have : normLe (norm L) (norm R) = true := by
          revert hw w0; cases normLe (norm L) (norm R) <;> simp [b2w]
        obtain ⟨v, e₄, h⟩ := bindR (equivW.k_pc_all_2.none ..) h
        rw [equivW.k_pc_all_2.arm1] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨he₁.trans he₂, ?_⟩
        rw [pallW_ok hN n _ _ _ _ _ hb' (ha.mono he₂) e₄]
        simp [Level.isEquiv, hb, this]
    · simp only [ne_eq, z0, not_false_eq_true, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hb : (L == R) = true := by revert hz z0; cases (L == R) <;> simp [b2w]
      exact ⟨HeapExt.refl _, by simp [Level.isEquiv, hb, b2w]⟩

/-! ## Lists -/

/-- The words `A[a .. a + n)` are pointers to the levels `ls`. -/
inductive LvsR (N : Word → Name → Prop) (m : Mem) : Word → Word → List Level → Prop
  | nil {a : Word} : LvsR N m a 0 []
  | cons {a n : Word} {l : Level} {ls : List Level} : n ≠ 0 → LvR N m (prd m a) l →
      LvsR N m (a + 1) (n - 1) ls → LvsR N m a n (l :: ls)

theorem LvsR.mono {m m' : Mem} (he : HeapExt m m') {a n : Word} {ls : List Level}
    (h : LvsR N m a n ls) : LvsR N m' a n ls := by
  induction h with
  | nil => exact .nil
  | cons hn hl _ ih =>
    refine .cons hn ?_ ih
    rw [prd_congr _ (he.arr POOL (by decide) (by decide)) (he.arr POOL1 (by decide) (by decide))]
    exact hl.mono he

theorem LvsR.zero {m : Mem} {a : Word} {ls : List Level} (h : LvsR N m a 0 ls) : ls = [] := by
  cases h with
  | nil => rfl
  | cons hn _ _ => exact absurd rfl hn

theorem LvsR.ne {m : Mem} {a n : Word} {ls : List Level} (h : LvsR N m a n ls) (hn : n ≠ 0) :
    ∃ l ls', ls = l :: ls' ∧ LvR N m (prd m a) l ∧ LvsR N m (a + 1) (n - 1) ls' := by
  cases h with
  | nil => exact absurd rfl hn
  | cons _ hl hls => exact ⟨_, _, rfl, hl, hls⟩

/-- **`lv_equivs` is `isEquivList`.** -/
@[refines ConLeche.Level.isEquivList]
theorem equivsW_ok (hN : NameRel N) (n : Nat) : ∀ (m m' : Mem) (a ln b k x : Word)
    (Ls Rs : List Level), LvsR N m a ln Ls → LvsR N m b k Rs →
    equivsW n m a ln b k = some (x, m') → HeapExt m m' ∧ x = b2w (Level.isEquivList Ls Rs) := by
  induction n with
  | zero => intro m m' a ln b k x Ls Rs _ _ h; simp [equivsW] at h
  | succ n ih =>
    intro m m' a ln b k x Ls Rs hL hR h
    by_cases c : ln = 0 ∨ k = 0
    · rw [equivsW.arm1 n m a ln b k c] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨HeapExt.refl _, ?_⟩
      rcases c with c | c
      · subst c; rw [hL.zero]
        by_cases hk : k = 0
        · subst hk; rw [hR.zero]; rfl
        · obtain ⟨r, rs, rfl, -, -⟩ := hR.ne hk
          simp [Ne.symm hk, Level.isEquivList, b2w]
      · subst c; rw [hR.zero]
        by_cases hk : ln = 0
        · subst hk; rw [hL.zero]; rfl
        · obtain ⟨l, ls, rfl, -, -⟩ := hL.ne hk
          simp [hk, Level.isEquivList, b2w]
    · rw [equivsW.arm2 n m a ln b k c] at h
      simp only [not_or] at c
      obtain ⟨l, ls, rfl, hl, hls⟩ := hL.ne c.1
      obtain ⟨r, rs, rfl, hr, hrs⟩ := hR.ne c.2
      obtain ⟨z, m₁, e, h⟩ := bindK (equivsW.k_lv_equiv.none ..) h
      obtain ⟨he₁, hz⟩ := equivW_ok hN n _ _ _ _ _ _ _ hl hr e
      by_cases z0 : z = 0
      · rw [equivsW.k_lv_equiv.arm1 (hc1 := z0)] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have : Level.isEquiv l r = false := by
          subst z0; revert hz; cases Level.isEquiv l r <;> simp [b2w]
        exact ⟨he₁, by simp [Level.isEquivList, this, b2w]⟩
      · rw [equivsW.k_lv_equiv.arm2 (hc1 := z0)] at h
        have : Level.isEquiv l r = true := by
          revert hz z0; cases Level.isEquiv l r <;> simp [b2w]
        obtain ⟨he₂, hx⟩ := ih _ _ _ _ _ _ _ _ _ (hls.mono he₁) (hrs.mono he₁) h
        exact ⟨he₁.trans he₂, by rw [hx]; simp [Level.isEquivList, this]⟩

end L.Arena
