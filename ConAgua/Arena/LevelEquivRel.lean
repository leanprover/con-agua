module

public import ConAgua.Arena.LevelEquiv
public import ConAgua.Arena.LevelNormGoRel
import ConAgua.Census.Attr

@[expose] public section

/-!
# `lv_leq_top`, `lv_equiv`, `lv_equivs` are `leq`, `isEquiv`, `isEquivList`

The refinement is semantic (the normal form is not con-leche's `Std.HashMap`, the flat lists are
in another order): each stage is sound against `Level.eval`, the normal-form stage also complete
(`leqNFW_ok`, `equivNFW_ok`), and con-leche's `leq_iff`/`isEquiv_iff` turn that into the
equations with `Level.leq`/`Level.isEquiv` (`leqTopW_ok`, `equivW_ok`), as con-ron's
`Refine/LevelCmp.lean`. Under the decoder `LvR` (and `LvsR` for the lists in `POOL`); the
answers are `b2w` of con-leche's.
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

/-- **`lv_always_zero` is `isAlwaysZero`**, the heap top put back. -/
theorem azW_ok (n : Nat) {m m' : Mem} {l x : Word} {L : Level} (hl : LvR N m l L)
    (h : azW n m l = some (x, m')) : HeapExt m m' ∧ x = b2w L.isAlwaysZero := by
  sorry

/-- **`leq_nf` is `leqNF`.** -/
@[refines ConLeche.Level.leqNF]
theorem leqNFW_ok (hN : NameRel N) (n : Nat) {m m' : Mem} {l r x : Word} {L R : Level}
    (hl : LvR N m l L) (hr : LvR N m r R) (h : leqNFW n m l r = some (x, m')) :
    HeapExt m m' ∧ x = b2w (Level.leqNF L R) := by
  sorry

/-- **`equiv_nf` is `isEquivNF`'s soundness, and its completeness away from `L = R`.** -/
@[refines ConLeche.Level.isEquivNF]
theorem equivNFW_ok (hN : NameRel N) (n : Nat) {m m' : Mem} {l r x : Word} {L R : Level}
    (hl : LvR N m l L) (hr : LvR N m r R) (h : equivNFW n m l r = some (x, m')) :
    HeapExt m m' ∧ (x = 0 ∨ x = 1) ∧ (x ≠ 0 → ∀ φ, eval φ L = eval φ R) ∧
      ((∀ φ, eval φ L = eval φ R) → L = R ∨ x ≠ 0) := by
  sorry

/-- **`lv_leq_top` is `leq`.** -/
@[refines ConLeche.Level.leq]
theorem leqTopW_ok (hN : NameRel N) (n : Nat) (m m' : Mem) (l r x : Word) (L R : Level)
    (hl : LvR N m l L) (hr : LvR N m r R) (h : leqTopW n m l r = some (x, m')) :
    HeapExt m m' ∧ x = b2w (Level.leq L R) := by
  sorry

/-- **`lv_equiv` is `isEquiv`.** -/
@[refines ConLeche.Level.isEquiv]
theorem equivW_ok (hN : NameRel N) (n : Nat) (m m' : Mem) (l r x : Word) (L R : Level)
    (hl : LvR N m l L) (hr : LvR N m r R) (h : equivW n m l r = some (x, m')) :
    HeapExt m m' ∧ x = b2w (Level.isEquiv L R) := by
  sorry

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
