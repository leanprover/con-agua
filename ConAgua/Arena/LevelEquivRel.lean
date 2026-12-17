module

public import ConAgua.Arena.LevelEquiv
public import ConAgua.Arena.LevelNormGoRel
import ConAgua.Census.Attr
import ConAgua.Arena.StoreRel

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

theorem b2w_ne_zero {a : Bool} : b2w a ≠ 0 ↔ a = true := by
  cases a <;> simp [b2w]

/-- The heap top put back after a run that only grew the heap: still `HeapExt`. -/
theorem HeapExt.reset_top {m m₁ : Mem} (he : HeapExt m m₁) :
    HeapExt m (m₁.set64 CTL 192 (htop m)) := by
  have hc : (CTL : TieredArray) ≠ LH := by decide
  refine HeapFrame.ext ⟨fun A h1 _ => ?_, fun k hk => ?_, ?_, fun k hk => ?_, fun b => ?_⟩
  · rw [Mem.arr64_set64_ne _ _ _ _ _ h1]; exact he.arr A ‹_› h1
  · rw [L.Arena.rdW_set64]
    rw [he.ctl k hk]; split <;> simp_all
  · simp only [htop, L.Arena.rdW_set64]
    split
    · simp_all
    · exact he.top
  · rw [Mem.arr64_set64_ne _ _ _ _ _ (Ne.symm hc)]; exact he.lh k hk
  · simp only [L.Mem.size64_set64]; exact he.size b

/-- Lists exact for `L` and `R` (the first `NFOK`): `listLe` decides `L ≤ R` everywhere. -/
theorem listLe_eq_leqNF {A B : List (Key × Nat)} {L R : Level} (hoA : NFOK A)
    (hA : ∀ φ, evalList φ A = eval φ L) (hB : ∀ φ, evalList φ B = eval φ R) :
    listLe A B = Level.leqNF L R := by
  apply Bool.eq_iff_iff.mpr
  rw [ConLeche.Level.leqNF_iff]
  constructor
  · intro h φ; have := listLe_sound h φ; rwa [hA, hB] at this
  · intro h; exact listLe_complete hoA.nozero fun φ => by rw [hA, hB]; exact h φ

/-- **`lv_always_zero` is `isAlwaysZero`**, the heap top put back. -/
theorem azW_ok (n : Nat) {m m' : Mem} {l x : Word} {L : Level} (hl : LvR N m l L)
    (h : azW n m l = some (x, m')) : HeapExt m m' ∧ x = b2w L.isAlwaysZero := by
  cases n with
  | zero => simp [azW] at h
  | succ n =>
    rw [azW.arm1] at h
    obtain ⟨z, m₁, e, h⟩ := bindK (azW.k_lv_zero.none ..) h
    rw [azW.k_lv_zero.arm1] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨he, hZ⟩ := zeroW_ok n _ _ _ _ _ hl e
    refine ⟨he.reset_top, ?_⟩
    unfold ConLeche.Level.isAlwaysZero
    rcases hZ with ⟨hx, hpw⟩ | ⟨hx, ps, hpw, hN⟩
    · rw [hx, hpw]; simp [b2w]
    · rw [hx, hpw]
      generalize hk : htop m₁ - htop m = k at hN
      cases hN with
      | nil =>
        have : htop m₁ = htop m := by grind
        simp only [htop] at this
        simp [this, b2w]
      | cons hk0 _ _ =>
        have : htop m₁ ≠ htop m := fun e => hk0 (by rw [← hk, e]; simp)
        simp only [htop] at this
        simp [this, b2w]

/-- **`leq_nf` is `leqNF`.** -/
@[refines ConLeche.Level.leqNF]
theorem leqNFW_ok (hN : NameRel N) (n : Nat) {m m' : Mem} {l r x : Word} {L R : Level}
    (hl : LvR N m l L) (hr : LvR N m r R) (h : leqNFW n m l r = some (x, m')) :
    HeapExt m m' ∧ x = b2w (Level.leqNF L R) := by
  cases n with
  | zero => simp [leqNFW] at h
  | succ n =>
    rw [leqNFW.arm1] at h
    obtain ⟨c, e₁, h⟩ := bindR (leqNFW.k_is_simple.none ..) h
    rw [leqNFW.k_is_simple.arm1] at h
    obtain ⟨d, e₂, h⟩ := bindR (leqNFW.k_is_simple_2.none ..) h
    have hc := isSimpleW_ok n hl e₁
    have hd := isSimpleW_ok n hr e₂
    by_cases hcd : c ≠ 0 ∧ d ≠ 0
    · rw [leqNFW.k_is_simple_2.arm1 _ _ _ _ _ _ hcd] at h
      obtain ⟨z, e₃, h⟩ := bindR (leqNFW.k_simple_le.none ..) h
      rw [leqNFW.k_simple_le.arm1] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hsl : isSimple L = true := b2w_ne_zero.mp (hc ▸ hcd.1)
      have hsr : isSimple R = true := b2w_ne_zero.mp (hd ▸ hcd.2)
      refine ⟨HeapExt.refl _, ?_⟩
      rw [simpleLeW_ok hN n hl hr hsl hsr e₃]
      simp [Level.leqNF, hsl, hsr]
    · rw [leqNFW.k_is_simple_2.arm2 _ _ _ _ _ _ hcd] at h
      obtain ⟨a, mm, m₁, e₃, h⟩ := bindT (leqNFW.k_norm_go.none ..) h
      rw [leqNFW.k_norm_go.arm1] at h
      obtain ⟨b, mm₂, m₂, e₄, h⟩ := bindT (leqNFW.k_norm_go_2.none ..) h
      rw [leqNFW.k_norm_go_2.arm1] at h
      obtain ⟨z, e₅, h⟩ := bindR (leqNFW.k_simple_le.none ..) h
      rw [leqNFW.k_simple_le.arm1] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨he₁, hm₁, A, hA, hoA, heA⟩ :=
        normGoW_ok hN n (P := []) hl .nil (fun h => absurd rfl h) e₃
      obtain ⟨he₂, -, B, hB, -, heB⟩ :=
        normGoW_ok hN n (P := []) (hr.mono he₁) hm₁ (fun h => absurd rfl h) e₄
      refine ⟨he₁.trans he₂, ?_⟩
      rw [pallW_ok hN n _ _ _ _ _ (hA.mono he₂) hB e₅,
        listLe_eq_leqNF hoA (fun φ => by simpa [preEvalL] using heA φ)
          (fun φ => by simpa [preEvalL] using heB φ)]

/-- **`equiv_nf` is `isEquivNF`'s soundness, and its completeness away from `L = R`.** -/
@[refines ConLeche.Level.isEquivNF]
theorem equivNFW_ok (hN : NameRel N) (n : Nat) {m m' : Mem} {l r x : Word} {L R : Level}
    (hl : LvR N m l L) (hr : LvR N m r R) (h : equivNFW n m l r = some (x, m')) :
    HeapExt m m' ∧ (x = 0 ∨ x = 1) ∧ (x ≠ 0 → ∀ φ, eval φ L = eval φ R) ∧
      ((∀ φ, eval φ L = eval φ R) → L = R ∨ x ≠ 0) := by
  cases n with
  | zero => simp [equivNFW] at h
  | succ n =>
    by_cases hz : lvG m r = 0
    · rw [equivNFW.arm1 _ _ _ _ hz] at h
      have hR : R = .zero := by cases hr <;> simp_all [lvG]
      subst hR
      obtain ⟨he, rfl⟩ := azW_ok n hl h
      refine ⟨he, by cases L.isAlwaysZero <;> simp [b2w], fun hx φ => ?_, fun hq => .inr ?_⟩
      · have := ConLeche.Level.isAlwaysZero_iff.mp (b2w_ne_zero.mp hx) φ
        simpa [eval] using this
      · exact b2w_ne_zero.mpr
          (ConLeche.Level.isAlwaysZero_iff.mpr fun φ => by simpa [eval] using hq φ)
    · rw [equivNFW.arm2 _ _ _ _ hz] at h
      obtain ⟨c, e₁, h⟩ := bindR (equivNFW.k_is_simple.none ..) h
      rw [equivNFW.k_is_simple.arm1] at h
      obtain ⟨d, e₂, h⟩ := bindR (equivNFW.k_is_simple_2.none ..) h
      have hc := isSimpleW_ok n hl e₁
      have hd := isSimpleW_ok n hr e₂
      by_cases hcd : c ≠ 0 ∧ d ≠ 0
      · rw [equivNFW.k_is_simple_2.arm1 _ _ _ _ _ _ hcd] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hsl : isSimple L = true := b2w_ne_zero.mp (hc ▸ hcd.1)
        have hsr : isSimple R = true := b2w_ne_zero.mp (hd ▸ hcd.2)
        exact ⟨HeapExt.refl _, .inl rfl, fun h => absurd rfl h,
          fun hq => .inl (ConLeche.Level.eq_of_simple hsl hsr hq)⟩
      · rw [equivNFW.k_is_simple_2.arm2 _ _ _ _ _ _ hcd] at h
        obtain ⟨a, mm, m₁, e₃, h⟩ := bindT (equivNFW.k_norm_go.none ..) h
        rw [equivNFW.k_norm_go.arm1] at h
        obtain ⟨b, mm₂, m₂, e₄, h⟩ := bindT (equivNFW.k_norm_go_2.none ..) h
        rw [equivNFW.k_norm_go_2.arm1] at h
        obtain ⟨a', m₃, e₅, h⟩ := bindK (equivNFW.k_nf_min.none ..) h
        rw [equivNFW.k_nf_min.arm1] at h
        obtain ⟨b', m₄, e₆, h⟩ := bindK (equivNFW.k_nf_min_2.none ..) h
        rw [equivNFW.k_nf_min_2.arm1] at h
        obtain ⟨z, e₇, h⟩ := bindR (equivNFW.k_nf_all_in.none ..) h
        obtain ⟨he₁, hm₁, A, hA, hoA, heA⟩ :=
          normGoW_ok hN n (P := []) hl .nil (fun h => absurd rfl h) e₃
        obtain ⟨he₂, -, B, hB, hoB, heB⟩ :=
          normGoW_ok hN n (P := []) (hr.mono he₁) hm₁ (fun h => absurd rfl h) e₄
        have hA₂ := hA.mono he₂
        obtain ⟨he₃, hMA⟩ := minW_ok hN n hA₂ hA₂ e₅
        obtain ⟨he₄, hMB⟩ := minW_ok hN n (hB.mono he₃) (hB.mono he₃) e₆
        replace hMA : NfR N m₃ a' (minA A) := hMA
        replace hMB : NfR N m₄ b' (minA B) := hMB
        have hz := allInW_ok hN n (hMA.mono he₄) hMB e₇
        have hcan := canon_eq_iff hoA hoB
        have hiff : (∀ φ, evalList φ A = evalList φ B) ↔ ∀ φ, eval φ L = eval φ R := by
          have ea : ∀ φ, evalList φ A = eval φ L := fun φ => by simpa [preEvalL] using heA φ
          have eb : ∀ φ, evalList φ B = eval φ R := fun φ => by simpa [preEvalL] using heB φ
          exact ⟨fun H φ => by rw [← ea, ← eb]; exact H φ, fun H φ => by rw [ea, eb]; exact H φ⟩
        have hext := ((he₁.trans he₂).trans he₃).trans he₄
        by_cases z0 : z = 0
        · rw [equivNFW.k_nf_all_in.arm1 _ _ _ _ _ z0] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨hext, .inl rfl, fun h => absurd rfl h, fun hq => ?_⟩
          have := (hcan.mpr (hiff.mpr hq))
          simp only [Bool.and_eq_true] at this
          rw [hz, this.1] at z0; simp [b2w] at z0
        · rw [equivNFW.k_nf_all_in.arm2 _ _ _ _ _ z0] at h
          obtain ⟨w, e₈, h⟩ := bindR (equivNFW.k_nf_all_in_2.none ..) h
          rw [equivNFW.k_nf_all_in_2.arm1] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hw := allInW_ok hN n hMB (hMA.mono he₄) e₈
          have h1 : allInA (minA A) (minA B) = true := by rw [hz] at z0; exact b2w_ne_zero.mp z0
          refine ⟨hext, by rw [hw]; cases allInA (minA B) (minA A) <;> simp [b2w], fun hx => ?_,
            fun hq => .inr ?_⟩
          · have h2 : allInA (minA B) (minA A) = true := by rw [hw] at hx; exact b2w_ne_zero.mp hx
            exact hiff.mp (hcan.mp (by simp [h1, h2]))
          · have := (hcan.mpr (hiff.mpr hq))
            simp only [Bool.and_eq_true] at this
            rw [hw, this.2]; simp [b2w]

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
    by_cases z0 : z = 0
    · rw [leqTopW.k_lv_eq.arm2 _ _ _ _ _ z0] at h
      obtain ⟨a, m₁, e₁, h⟩ := bindK (leqTopW.k_flat.none ..) h
      rw [leqTopW.k_flat.arm1] at h
      obtain ⟨b, m₂, e₂, h⟩ := bindK (leqTopW.k_flat_2.none ..) h
      rw [leqTopW.k_flat_2.arm1] at h
      obtain ⟨w, e₃, h⟩ := bindR (leqTopW.k_fl_le.none ..) h
      obtain ⟨he₁, FA, hFA, heA⟩ := flatW_ok hN n hl e₁
      obtain ⟨he₂, FB, hFB, heB⟩ := flatW_ok hN n (hr.mono he₁) e₂
      by_cases w0 : w = 0
      · rw [leqTopW.k_fl_le.arm2 _ _ _ _ _ w0] at h
        obtain ⟨he₃, hx⟩ := leqNFW_ok hN n ((hl.mono he₁).mono he₂) ((hr.mono he₁).mono he₂) h
        refine ⟨(he₁.trans he₂).trans he₃, ?_⟩
        rw [hx]; congr 1
        apply Bool.eq_iff_iff.mpr
        rw [ConLeche.Level.leqNF_iff, ConLeche.Level.leq_iff]
      · rw [leqTopW.k_fl_le.arm1 _ _ _ _ _ w0] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hs := flLeW_ok hN n (hFA.mono he₂) hFB e₃ w0
        refine ⟨he₁.trans he₂, ?_⟩
        have : Level.leq L R = true :=
          ConLeche.Level.leq_iff.mpr fun φ => by rw [← heA φ, ← heB φ]; exact hs φ
        simp [this, b2w]
    · rw [leqTopW.k_lv_eq.arm1 _ _ _ _ _ z0] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hb : (L == R) = true := b2w_ne_zero.mp (hz ▸ z0)
      have : Level.leq L R = true := by simp [Level.leq, hb]
      exact ⟨HeapExt.refl _, by simp [this, b2w]⟩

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
    by_cases z0 : z = 0
    · rw [equivW.k_lv_eq.arm2 _ _ _ _ _ z0] at h
      have hne : L ≠ R := fun e => by subst e; simp [b2w] at hz; rw [hz] at z0; exact absurd z0 (by decide)
      obtain ⟨a, m₁, e₁, h⟩ := bindK (equivW.k_flat.none ..) h
      rw [equivW.k_flat.arm1] at h
      obtain ⟨b, m₂, e₂, h⟩ := bindK (equivW.k_flat_2.none ..) h
      rw [equivW.k_flat_2.arm1] at h
      obtain ⟨w, e₃, h⟩ := bindR (equivW.k_fl_beq.none ..) h
      obtain ⟨he₁, FA, hFA, heA⟩ := flatW_ok hN n hl e₁
      obtain ⟨he₂, FB, hFB, heB⟩ := flatW_ok hN n (hr.mono he₁) e₂
      by_cases w0 : w = 0
      · rw [equivW.k_fl_beq.arm2 _ _ _ _ _ w0] at h
        obtain ⟨he₃, h01, hs, hc⟩ :=
          equivNFW_ok hN n ((hl.mono he₁).mono he₂) ((hr.mono he₁).mono he₂) h
        refine ⟨(he₁.trans he₂).trans he₃, ?_⟩
        rcases h01 with rfl | rfl
        · have : Level.isEquiv L R = false := by
            cases e : Level.isEquiv L R
            · rfl
            · rcases hc (ConLeche.Level.isEquiv_iff.mp e) with h' | h'
              · exact absurd h' hne
              · exact absurd rfl h'
          simp [this, b2w]
        · have : Level.isEquiv L R = true :=
            ConLeche.Level.isEquiv_iff.mpr (hs (by decide))
          simp [this, b2w]
      · rw [equivW.k_fl_beq.arm1 _ _ _ _ _ w0] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hAB := flBeqW_ok hN n (hFA.mono he₂) hFB e₃ w0
        subst hAB
        refine ⟨he₁.trans he₂, ?_⟩
        have : Level.isEquiv L R = true :=
          ConLeche.Level.isEquiv_iff.mpr fun φ => by rw [← heA φ, ← heB φ]
        simp [this, b2w]
    · rw [equivW.k_lv_eq.arm1 _ _ _ _ _ z0] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hb : (L == R) = true := b2w_ne_zero.mp (hz ▸ z0)
      exact ⟨HeapExt.refl _, by simp [ConLeche.Level.isEquiv_of_beq hb, b2w]⟩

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
