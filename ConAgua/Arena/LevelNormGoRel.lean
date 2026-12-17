module

public import ConAgua.Arena.LevelNormGo
public import ConAgua.Arena.LevelNormRel
public import ConAgua.Arena.LevelFlatRel
import ConAgua.Census.Attr
-- `import all`: the proofs unfold `evalFlat`, `evalList`, `pieceEval` and `Holds`, which
-- `ConLeche.Verify.Level` does not expose.
import all ConLeche.Verify.Level
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop

@[expose] public section

/-!
# The normal form of a level is exact, and the canonical forms decide equality

* **The memo** (`MmR`): every node of the trie holds a level pointer and an `NFOK` normal form
  exact for its level (`EntOK`). `mmFindW_ok`: a hit is such an entry for the key; `mmPutW_ok`:
  the trie with one more such entry. Nothing about the trie's shape is needed: a miss only costs
  the recomputation.
* `normGoW_ok`: `norm_go(l, pre, hp, mm)` returns an `NFOK` normal form exact for `l` (`hp = 0`)
  or for `imax P l` (`hp ≠ 0`, `pre` the normal form `P`), and a memo that is still `MmR`:
  con-leche's `normGo_spec`, by induction on the L fuel.
* The canonical form (con-leche's `NF.minimize`, `norm_eq_iff`, on lists with set-guards, as
  con-ron's `Refine/LevelCanon.lean`): `minA L` keeps the pieces of `L` that no piece at another
  key dominates (`minA_mem`); two `NFOK` lists exact for levels equal at every assignment have the
  same minimised pieces up to `KeyEq` (`canon_abs`, Géran's separation argument through
  con-leche's `exists_pieceLe`). `minW_ok`, `allInW_ok`: `nf_min` and `nf_all_in` compute them.
-/

namespace L.Arena

open ConLeche ConLeche.Level

variable {N : Word → Name → Prop} {m m' : Mem}

theorem b2w_ne_zero {b : Bool} : b2w b ≠ 0 ↔ b = true := by cases b <;> decide

theorem b2w_eq_zero {b : Bool} : b2w b = 0 ↔ b = false := by cases b <;> decide

/-! ## The memo -/

/-- A memo entry: the key is a level pointer, the value an `NFOK` normal form exact for it. -/
def EntOK (N : Word → Name → Prop) (m : Mem) (key v : Word) : Prop :=
  ∃ L A, LvR N m key L ∧ NfR N m v A ∧ NFOK A ∧ ∀ φ, evalList φ A = eval φ L

/-- **The memo**: a trie whose every node holds an entry. -/
inductive MmR (N : Word → Name → Prop) (m : Mem) : Word → Prop
  | nil : MmR N m 0
  | node {t key v kids l r : Word} : Cell m t key v kids → Cell m kids l r 0 →
      EntOK N m key v → MmR N m l → MmR N m r → MmR N m t

theorem EntOK.mono (he : HeapExt m m') {key v : Word} (h : EntOK N m key v) : EntOK N m' key v := by
  obtain ⟨L, A, hl, ha, ho, hv⟩ := h
  exact ⟨L, A, hl.mono he, ha.mono he, ho, hv⟩

theorem MmR.mono (he : HeapExt m m') {t : Word} (h : MmR N m t) : MmR N m' t := by
  induction h with
  | nil => exact .nil
  | node hc hk he' _ _ ih1 ih2 => exact .node (hc.mono he) (hk.mono he) (he'.mono he) ih1 ih2

/-- **`mm_find`**: a hit is an entry for the key. -/
@[refines_part ConLeche.Level.Memo "probe"]
theorem mmFindW_ok (n : Nat) : ∀ {t key h f : Word}, MmR N m t → mmFindW n m t key h = some f →
    f = 0 ∨ ∃ v kids, Cell m f key v kids ∧ EntOK N m key v := by
  induction n with
  | zero => intro t key h f _ e; simp [mmFindW] at e
  | succ n ih =>
    intro t key h f ht e
    rw [mmFindW.eq_2] at e
    cases ht with
    | nil => simp at e; exact .inl e.symm
    | @node t k v kids l r hc hk hent hl hr =>
      obtain ⟨c1, -, c3⟩ := hc.fields
      obtain ⟨d1, d2, -⟩ := hk.fields
      simp only [hc.1, ↓reduceIte, c1, c3, d1, d2] at e
      by_cases hkk : k = key
      · subst hkk; simp at e; subst e; exact .inr ⟨v, kids, hc, hent⟩
      · simp only [hkk, ↓reduceIte] at e
        split at e
        · exact ih hl e
        · exact ih hr e

/-- **`mm_put`**: the trie with one more entry. -/
@[refines_part ConLeche.Level.Memo "insert"]
theorem mmPutW_ok (n : Nat) : ∀ {m m' : Mem} {t key v h r : Word}, MmR N m t → EntOK N m key v →
    mmPutW n m t key v h = some (r, m') → HeapExt m m' ∧ MmR N m' r := by
  induction n with
  | zero => intro m m' t key v h r _ _ e; simp [mmPutW] at e
  | succ n ih =>
    intro m m' t key v h r ht hv e
    cases ht with
    | nil =>
      rw [mmPutW.arm1 (hc1 := rfl)] at e
      obtain ⟨x, m₁, e₁, e⟩ := bindK (mmPutW.k_lh_mk.none ..) e
      rw [mmPutW.k_lh_mk.arm1] at e
      obtain ⟨he₁, hx⟩ := cell_mk e₁
      obtain ⟨he₂, hr⟩ := cell_mk e
      exact ⟨he₁.trans he₂, .node hr (hx.mono he₂) ((hv.mono he₁).mono he₂) .nil .nil⟩
    | @node t k w kids l r₀ hc hk hent hl hr =>
      obtain ⟨c1, c2, c3⟩ := hc.fields
      obtain ⟨d1, d2, -⟩ := hk.fields
      by_cases hkk : k = key
      · rw [mmPutW.arm2 (hc1 := hc.1) (hc2 := by rw [c1, hkk]), c3] at e
        obtain ⟨he, hr'⟩ := cell_mk e
        exact ⟨he, .node hr' (hk.mono he) (hv.mono he) (hl.mono he) (hr.mono he)⟩
      · by_cases hb : h >>> 63 = 0
        · rw [mmPutW.arm3 (hc1 := hc.1) (hc2 := by rw [c1]; exact hkk) (hc3 := hb), c1, c2, c3,
            d1, d2] at e
          obtain ⟨l', m₁, e₁, e⟩ := bindK (mmPutW.k_mm_put.none ..) e
          rw [mmPutW.k_mm_put.arm1, mmPutW.j1.arm1] at e
          obtain ⟨x, m₂, e₂, e⟩ := bindK (mmPutW.k_lh_mk_2.none ..) e
          rw [mmPutW.k_lh_mk_2.arm1] at e
          obtain ⟨he₁, hl'⟩ := ih hl hv e₁
          obtain ⟨he₂, hx⟩ := cell_mk e₂
          obtain ⟨he₃, hr'⟩ := cell_mk e
          refine ⟨(he₁.trans he₂).trans he₃, .node hr' (hx.mono he₃)
            (((hent.mono he₁).mono he₂).mono he₃) ((hl'.mono he₂).mono he₃)
            (((hr.mono he₁).mono he₂).mono he₃)⟩
        · rw [mmPutW.arm4 (hc1 := hc.1) (hc2 := by rw [c1]; exact hkk) (hc3 := hb), c1, c2, c3,
            d1, d2] at e
          obtain ⟨r', m₁, e₁, e⟩ := bindK (mmPutW.k_mm_put_2.none ..) e
          rw [mmPutW.k_mm_put_2.arm1, mmPutW.j1.arm1] at e
          obtain ⟨x, m₂, e₂, e⟩ := bindK (mmPutW.k_lh_mk_2.none ..) e
          rw [mmPutW.k_lh_mk_2.arm1] at e
          obtain ⟨he₁, hr'⟩ := ih hr hv e₁
          obtain ⟨he₂, hx⟩ := cell_mk e₂
          obtain ⟨he₃, hn⟩ := cell_mk e
          refine ⟨(he₁.trans he₂).trans he₃, .node hn (hx.mono he₃)
            (((hent.mono he₁).mono he₂).mono he₃) (((hl.mono he₁).mono he₂).mono he₃)
            ((hr'.mono he₂).mono he₃)⟩

/-! ## `norm_go` -/

/-- What `norm_go(l, pre, hp, _)` computes: `l`, or `imax P l`. -/
def preEvalL (φ : Name → Nat) (hp : Word) (P : List (Key × Nat)) (L : Level) : Nat :=
  if hp = 0 then eval φ L else if eval φ L = 0 then 0 else max (evalList φ P) (eval φ L)

theorem preEvalL_zero (φ : Name → Nat) (P : List (Key × Nat)) (L : Level) :
    preEvalL φ 0 P L = eval φ L := by simp [preEvalL]

theorem preEvalL_one (φ : Name → Nat) (P : List (Key × Nat)) (L : Level) :
    preEvalL φ 1 P L = if eval φ L = 0 then 0 else max (evalList φ P) (eval φ L) := by
  simp [preEvalL]

/-- **`norm_go` is `normGo`: an exact `NFOK` normal form, and a memo.** -/
@[refines ConLeche.Level.normGo]
theorem normGoW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {l pre hp mm x mm' : Word}
    {L : Level} {P : List (Key × Nat)}, LvR N m l L → MmR N m mm →
    (hp ≠ 0 → NfR N m pre P ∧ NFOK P) → normGoW n m l pre hp mm = some (x, mm', m') →
    HeapExt m m' ∧ MmR N m' mm' ∧ ∃ A, NfR N m' x A ∧ NFOK A ∧
      ∀ φ, evalList φ A = preEvalL φ hp P L := by
  induction n with
  | zero => intro m m' l pre hp mm x mm' L P _ _ _ h; rw [normGoW.eq_1] at h; cases h
  | succ n ih =>
    intro m m' l pre hp mm x mm' L P hl hmm hpre h
    have no0 : ∀ {m₀ : Mem} {q : Word}, (0 : Word) ≠ 0 →
        NfR N m₀ q ([] : List (Key × Nat)) ∧ NFOK [] :=
      fun h => absurd rfl h
    by_cases hp0 : hp = 0
    · subst hp0
      have hl0 := hl
      cases hl with
      | zero hv =>
        rw [normGoW.arm3 (hc1 := rfl) (hc2 := (lv_fields hv).1)] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨HeapExt.refl _, hmm, [], .nil, .nil, fun φ => by simp [preEvalL, evalList, eval]⟩
      | @param _ a b X hv hn =>
        obtain ⟨g1, a1, -⟩ := lv_fields hv
        rw [normGoW.arm4 (hc1 := rfl) (hc2 := by rw [g1]; decide) (hc3 := g1), a1] at h
        obtain ⟨x₁, m₁, e₁, h⟩ := bindK (normGoW.k_lh_mk.none ..) h
        rw [normGoW.k_lh_mk.arm1] at h
        obtain ⟨x₂, m₂, e₂, h⟩ := bindK (normGoW.k_lh_mk_2.none ..) h
        rw [normGoW.k_lh_mk_2.arm1] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨he₁, hc₁⟩ := cell_mk e₁
        obtain ⟨he₂, hc₂⟩ := cell_mk e₂
        have hN' : NfR N m₂ x₂ [(([], some X), (0 : Word).toNat)] :=
          .cons hc₂ (.mk (hc₁.mono he₂) (.var hn .nil) (by simp)) .nil
        refine ⟨he₁.trans he₂, (hmm.mono he₁).mono he₂, _, hN', ⟨by simp, by simp, by simp⟩,
          fun φ => ?_⟩
        simp only [preEvalL, ↓reduceIte, evalList, pieceEval, eval, UInt64.toNat_zero]
        by_cases hx : φ X = 0 <;> simp [Holds, hx]
      | @succ _ a A' hv hu =>
        obtain ⟨g1, a1, -⟩ := lv_fields hv
        rw [normGoW.arm5 (hc1 := rfl) (hc2 := by rw [g1]; decide) (hc3 := by rw [g1]; decide)
          (hc4 := g1), a1] at h
        obtain ⟨x₁, mm₁, m₁, e₁, h⟩ := bindT (normGoW.k_norm_go_4.none ..) h
        rw [normGoW.k_norm_go_4.arm1] at h
        obtain ⟨y, m₂, e₂, h⟩ := bindK (normGoW.k_nf_imax.none ..) h
        rw [normGoW.k_nf_imax.arm1] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨he₁, hm₁, A, hA, hoA, hev⟩ := ih hu hmm no0 e₁
        obtain ⟨he₂, hy⟩ := succW_ok hN n hA e₂
        refine ⟨he₁.trans he₂, hm₁.mono he₂, _, hy, succA_ok hoA, fun φ => ?_⟩
        rw [succA_eval, hev, preEvalL_zero, preEvalL_zero]; rfl
      | @max _ a b L₁ L₂ hv ha hb =>
        obtain ⟨g1, a1, b1⟩ := lv_fields hv
        rw [normGoW.arm6 (hc1 := rfl) (hc2 := by rw [g1]; decide) (hc3 := by rw [g1]; decide)
          (hc4 := by rw [g1]; decide), g1, a1, b1] at h
        obtain ⟨c, -, h⟩ := bindR (normGoW.k_is_simple.none ..) h
        rw [normGoW.k_is_simple.arm1] at h
        obtain ⟨d, -, h⟩ := bindR (normGoW.k_is_simple_2.none ..) h
        by_cases cd : c ≠ 0 ∧ d ≠ 0
        · rw [normGoW.k_is_simple_2.arm1 (hc1 := cd)] at h
          obtain ⟨x₁, mm₁, m₁, e₁, h⟩ := bindT (normGoW.k_norm_go_5.none ..) h
          rw [normGoW.k_norm_go_5.arm1 (hc1 := rfl)] at h
          obtain ⟨x₂, mm₂, m₂, e₂, h⟩ := bindT (normGoW.k_norm_go_6.none ..) h
          rw [normGoW.k_norm_go_6.arm1] at h
          obtain ⟨y, m₃, e₃, h⟩ := bindK (normGoW.k_nf_union_2.none ..) h
          rw [normGoW.k_nf_union_2.arm1] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨he₁, hm₁, A, hA, hoA, hevA⟩ := ih ha hmm no0 e₁
          obtain ⟨he₂, hm₂, B, hB, hoB, hevB⟩ := ih (hb.mono he₁) hm₁ no0 e₂
          obtain ⟨he₃, hy⟩ := unionW_ok hN n (hA.mono he₂) hB e₃
          refine ⟨(he₁.trans he₂).trans he₃, hm₂.mono he₃, _, hy, unionA_ok hoA hoB,
            fun φ => ?_⟩
          rw [unionA_eval, hevA, hevB]; simp [preEvalL, eval]
        · rw [normGoW.k_is_simple_2.arm2 (hc1 := cd)] at h
          obtain ⟨f, ef, h⟩ := bindR (normGoW.k_mm_find.none ..) h
          by_cases f0 : f ≠ 0
          · rw [normGoW.k_mm_find.arm1 (hc1 := f0)] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            rcases mmFindW_ok n hmm ef with hf | ⟨v, kids, hc, L', A, hl', hA, hoA, hev⟩
            · exact absurd hf f0
            · have e := LvR.fn hN hl0 hl'
              subst e
              rw [hc.fields.2.1]
              exact ⟨HeapExt.refl _, hmm, A, hA, hoA, fun φ => by rw [hev, preEvalL_zero]⟩
          · simp only [ne_eq, Decidable.not_not] at f0
            rw [normGoW.k_mm_find.arm2 (hc1 := f0)] at h
            obtain ⟨x₁, mm₁, m₁, e₁, h⟩ := bindT (normGoW.k_norm_go_7.none ..) h
            rw [normGoW.k_norm_go_7.arm1 (hc1 := rfl)] at h
            obtain ⟨x₂, mm₂, m₂, e₂, h⟩ := bindT (normGoW.k_norm_go_8.none ..) h
            rw [normGoW.k_norm_go_8.arm1] at h
            obtain ⟨y, m₃, e₃, h⟩ := bindK (normGoW.k_nf_union_3.none ..) h
            rw [normGoW.k_nf_union_3.arm1, normGoW.j1.arm1] at h
            obtain ⟨mm₄, m₄, e₄, h⟩ := bindK (normGoW.k_mm_put.none ..) h
            rw [normGoW.k_mm_put.arm1] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨he₁, hm₁, A, hA, hoA, hevA⟩ := ih ha hmm no0 e₁
            obtain ⟨he₂, hm₂, B, hB, hoB, hevB⟩ := ih (hb.mono he₁) hm₁ no0 e₂
            obtain ⟨he₃, hy⟩ := unionW_ok hN n (hA.mono he₂) hB e₃
            have hev : ∀ φ, evalList φ (unionA A B) = eval φ (.max L₁ L₂) := fun φ => by
              rw [unionA_eval, hevA, hevB, preEvalL_zero, preEvalL_zero]; rfl
            have he₁₃ := (he₁.trans he₂).trans he₃
            obtain ⟨he₄, hm₄⟩ := mmPutW_ok n (hm₂.mono he₃)
              ⟨_, _, hl0.mono he₁₃, hy, unionA_ok hoA hoB, hev⟩ e₄
            exact ⟨he₁₃.trans he₄, hm₄, _, hy.mono he₄, unionA_ok hoA hoB,
              fun φ => by rw [hev, preEvalL_zero]⟩
      | @imax _ a b L₁ L₂ hv ha hb =>
        obtain ⟨g1, a1, b1⟩ := lv_fields hv
        rw [normGoW.arm6 (hc1 := rfl) (hc2 := by rw [g1]; decide) (hc3 := by rw [g1]; decide)
          (hc4 := by rw [g1]; decide), g1, a1, b1] at h
        obtain ⟨c, -, h⟩ := bindR (normGoW.k_is_simple.none ..) h
        rw [normGoW.k_is_simple.arm1] at h
        obtain ⟨d, -, h⟩ := bindR (normGoW.k_is_simple_2.none ..) h
        have hone : (1 : Word) ≠ 0 := by decide
        have himax : ∀ φ, eval φ (.imax L₁ L₂) =
            if eval φ L₂ = 0 then 0 else max (eval φ L₁) (eval φ L₂) := fun φ => rfl
        by_cases cd : c ≠ 0 ∧ d ≠ 0
        · rw [normGoW.k_is_simple_2.arm1 (hc1 := cd)] at h
          obtain ⟨x₁, mm₁, m₁, e₁, h⟩ := bindT (normGoW.k_norm_go_5.none ..) h
          rw [normGoW.k_norm_go_5.arm2 (hc1 := by decide)] at h
          obtain ⟨x₂, mm₂, m₂, e₂, h⟩ := bindT (normGoW.k_norm_go_2.none ..) h
          rw [normGoW.k_norm_go_2.arm1] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨he₁, hm₁, A, hA, hoA, hevA⟩ := ih ha hmm no0 e₁
          obtain ⟨he₂, hm₂, B, hB, hoB, hevB⟩ :=
            ih (hb.mono he₁) hm₁ (fun _ => ⟨hA, hoA⟩) e₂
          refine ⟨he₁.trans he₂, hm₂, B, hB, hoB, fun φ => ?_⟩
          rw [hevB, preEvalL_one, preEvalL_zero, himax, hevA, preEvalL_zero]
        · rw [normGoW.k_is_simple_2.arm2 (hc1 := cd)] at h
          obtain ⟨f, ef, h⟩ := bindR (normGoW.k_mm_find.none ..) h
          by_cases f0 : f ≠ 0
          · rw [normGoW.k_mm_find.arm1 (hc1 := f0)] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            rcases mmFindW_ok n hmm ef with hf | ⟨v, kids, hc, L', A, hl', hA, hoA, hev⟩
            · exact absurd hf f0
            · have e := LvR.fn hN hl0 hl'
              subst e
              rw [hc.fields.2.1]
              exact ⟨HeapExt.refl _, hmm, A, hA, hoA, fun φ => by rw [hev, preEvalL_zero]⟩
          · simp only [ne_eq, Decidable.not_not] at f0
            rw [normGoW.k_mm_find.arm2 (hc1 := f0)] at h
            obtain ⟨x₁, mm₁, m₁, e₁, h⟩ := bindT (normGoW.k_norm_go_7.none ..) h
            rw [normGoW.k_norm_go_7.arm2 (hc1 := by decide)] at h
            obtain ⟨x₂, mm₂, m₂, e₂, h⟩ := bindT (normGoW.k_norm_go_9.none ..) h
            rw [normGoW.k_norm_go_9.arm1, normGoW.j1.arm1] at h
            obtain ⟨mm₄, m₄, e₄, h⟩ := bindK (normGoW.k_mm_put.none ..) h
            rw [normGoW.k_mm_put.arm1] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨he₁, hm₁, A, hA, hoA, hevA⟩ := ih ha hmm no0 e₁
            obtain ⟨he₂, hm₂, B, hB, hoB, hevB⟩ :=
              ih (hb.mono he₁) hm₁ (fun _ => ⟨hA, hoA⟩) e₂
            have hev : ∀ φ, evalList φ B = eval φ (.imax L₁ L₂) := fun φ => by
              rw [hevB, preEvalL_one, himax, hevA, preEvalL_zero]
            have he₁₂ := he₁.trans he₂
            obtain ⟨he₄, hm₄⟩ := mmPutW_ok n hm₂ ⟨_, _, hl0.mono he₁₂, hB, hoB, hev⟩ e₄
            exact ⟨he₁₂.trans he₄, hm₄, B, hB.mono he₄, hoB, fun φ => by rw [hev, preEvalL_zero]⟩
    · obtain ⟨hP, hoP⟩ := hpre hp0
      have hev' : ∀ φ, preEvalL φ hp P L =
          if eval φ L = 0 then 0 else max (evalList φ P) (eval φ L) := fun φ => by
        simp [preEvalL, hp0]
      by_cases g3 : lvG m l = 3
      · rw [normGoW.arm1 (hc1 := hp0) (hc2 := g3)] at h
        cases hl with
        | @imax _ a b L₁ L₂ hv ha hb =>
          obtain ⟨-, a1, b1⟩ := lv_fields hv
          rw [a1, b1] at h
          obtain ⟨x₁, mm₁, m₁, e₁, h⟩ := bindT (normGoW.k_norm_go.none ..) h
          rw [normGoW.k_norm_go.arm1] at h
          obtain ⟨y, m₂, e₂, h⟩ := bindK (normGoW.k_nf_union.none ..) h
          rw [normGoW.k_nf_union.arm1] at h
          obtain ⟨x₃, mm₃, m₃, e₃, h⟩ := bindT (normGoW.k_norm_go_2.none ..) h
          rw [normGoW.k_norm_go_2.arm1] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          obtain ⟨he₁, hm₁, A, hA, hoA, hevA⟩ := ih ha hmm no0 e₁
          obtain ⟨he₂, hy⟩ := unionW_ok hN n (hP.mono he₁) hA e₂
          obtain ⟨he₃, hm₃, B, hB, hoB, hevB⟩ :=
            ih ((hb.mono he₁).mono he₂) (hm₁.mono he₂) (fun _ => ⟨hy, unionA_ok hoP hoA⟩) e₃
          refine ⟨(he₁.trans he₂).trans he₃, hm₃, B, hB, hoB, fun φ => ?_⟩
          rw [hevB, preEvalL_one, hev', unionA_eval, hevA, preEvalL_zero]
          simp only [eval]
          split <;> split <;> simp_all <;> omega
        | zero hv => rw [(lv_fields hv).1] at g3; cases g3
        | succ hv _ => rw [(lv_fields hv).1] at g3; cases g3
        | max hv _ _ => rw [(lv_fields hv).1] at g3; cases g3
        | param hv _ => rw [(lv_fields hv).1] at g3; cases g3
      · rw [normGoW.arm2 (hc1 := hp0) (hc2 := g3)] at h
        obtain ⟨x₁, mm₁, m₁, e₁, h⟩ := bindT (normGoW.k_norm_go_3.none ..) h
        rw [normGoW.k_norm_go_3.arm1] at h
        obtain ⟨y, m₂, e₂, h⟩ := bindK (normGoW.k_nf_imax.none ..) h
        rw [normGoW.k_nf_imax.arm1] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨he₁, hm₁, A, hA, hoA, hevA⟩ := ih hl hmm no0 e₁
        obtain ⟨he₂, hy⟩ := imaxW_ok hN n (hP.mono he₁) hA e₂
        refine ⟨he₁.trans he₂, hm₁.mono he₂, _, hy, imaxA_ok hoP hoA, fun φ => ?_⟩
        rw [imaxA_eval, hevA, preEvalL_zero, hev']

/-! ## The canonical form -/

/-- No piece of `M` at another key dominates `q`. -/
def undomB (M : List (Key × Nat)) (q : Key × Nat) : Bool :=
  M.all fun q' => !(pieceLe q.1 q.2 q'.1 q'.2 && !keyEqB q'.1 q.1)

/-- `NF.minimize`: the undominated pieces. -/
def minA (L : List (Key × Nat)) : List (Key × Nat) := L.filter (undomB L)

/-- Every piece of `a` is, up to `KeyEq`, a piece of `b` with the same offset. -/
def allInA (a b : List (Key × Nat)) : Bool :=
  a.all fun p => b.any fun q => keyEqB q.1 p.1 && q.2 == p.2

/-- Mutually dominating pieces whose parameter is not in their guard have `KeyEq` keys and the
same offset. -/
theorem pieceLe_antisymmK {key key' : Key} {k k' : Nat}
    (hk : ∀ x, key.2 = some x → x ∉ key.1) (hk' : ∀ x, key'.2 = some x → x ∉ key'.1)
    (h1 : pieceLe key k key' k' = true) (h2 : pieceLe key' k' key k = true) :
    KeyEq key key' ∧ k = k' := by
  obtain ⟨g, _ | x⟩ := key <;> obtain ⟨h, _ | y⟩ := key' <;>
    simp only [pieceLe, Bool.and_eq_true, decide_eq_true_eq, subsetNames_iff,
      List.contains_iff_mem, List.mem_cons, beq_iff_eq, Bool.false_eq_true] at h1 h2
  · obtain ⟨hkk, hs1⟩ := h1
    obtain ⟨hkk', hs2⟩ := h2
    exact ⟨⟨rfl, fun z => ⟨hs2 z, hs1 z⟩⟩, by omega⟩
  · obtain ⟨⟨rfl, hkk⟩, hs1⟩ := h1
    obtain ⟨⟨-, hkk'⟩, hs2⟩ := h2
    have hx := hk x rfl
    have hx' := hk' x rfl
    simp only at hx hx'
    refine ⟨⟨rfl, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩, by omega⟩
    · rcases hs2 z hz with rfl | hz'
      · exact absurd hz hx
      · exact hz'
    · rcases hs1 z hz with rfl | hz'
      · exact absurd hz hx'
      · exact hz'

/-- Two pieces of an `NFOK` list at `KeyEq` keys are the same piece. -/
theorem NFOK.key_unique {L : List (Key × Nat)} (hL : NFOK L) {p q : Key × Nat}
    (hp : p ∈ L) (hq : q ∈ L) (h : KeyEq p.1 q.1) : p = q := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
  have hd := List.pairwise_iff_getElem.mp hL.distinct
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact absurd h (hd i j hi hj hij)
  · rfl
  · exact absurd h.symm (hd j i hj hi hij)

/-- The piece `p` is dominated by no piece of `L` at another key. -/
def UndomK (L : List (Key × Nat)) (p : Key × Nat) : Prop :=
  ∀ q ∈ L, ¬ KeyEq q.1 p.1 → pieceLe p.1 p.2 q.1 q.2 = false

theorem undomB_iff {L : List (Key × Nat)} {p : Key × Nat} : undomB L p = true ↔ UndomK L p := by
  simp only [undomB, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    Bool.not_eq_false', UndomK]
  refine ⟨fun h q hq hne => ?_, fun h q hq => ?_⟩
  · rcases h q hq with h | h
    · exact h
    · exact absurd (keyEqB_iff.mp h) hne
  · by_cases hk : KeyEq q.1 p.1
    · exact .inr (keyEqB_iff.mpr hk)
    · exact .inl (h q hq hk)

theorem mem_minA {L : List (Key × Nat)} {p : Key × Nat} : p ∈ minA L ↔ p ∈ L ∧ UndomK L p := by
  simp only [minA, List.mem_filter, undomB_iff]

theorem allInA_iff {a b : List (Key × Nat)} :
    allInA a b = true ↔ ∀ p ∈ a, ∃ q ∈ b, KeyEq q.1 p.1 ∧ q.2 = p.2 := by
  simp only [allInA, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
    keyEqB_iff]

/-- Every piece of an `NFOK` list is dominated by an undominated one. -/
theorem exists_maxK {L : List (Key × Nat)} (hL : NFOK L) {p : Key × Nat} (hp : p ∈ L) :
    ∃ q ∈ L, UndomK L q ∧ pieceLe p.1 p.2 q.1 q.2 = true := by
  let above (p : Key × Nat) : Key × Nat → Bool :=
    fun q => !keyEqB q.1 p.1 && pieceLe p.1 p.2 q.1 q.2
  suffices ∀ n p, p ∈ L → (L.filter (above p)).length < n →
      ∃ q ∈ L, UndomK L q ∧ pieceLe p.1 p.2 q.1 q.2 = true from
    this _ p hp (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro p hp hn
    by_cases hd : ∃ q ∈ L, ¬ KeyEq q.1 p.1 ∧ pieceLe p.1 p.2 q.1 q.2 = true
    · obtain ⟨q, hq, hne, hle⟩ := hd
      have hlt : (L.filter (above q)).length < (L.filter (above p)).length := by
        refine ConLeche.Level.length_filter_lt (fun r hr hP => ?_) q hq ?_ ?_
        · simp only [above, Bool.and_eq_true, Bool.not_eq_true'] at hP ⊢
          refine ⟨?_, ConLeche.Level.pieceLe_trans (hL.nozero p hp) hle hP.2⟩
          cases e : keyEqB r.1 p.1
          · rfl
          · have hrp := hL.key_unique hr hp (keyEqB_iff.mp e)
            subst hrp
            exact absurd (pieceLe_antisymmK (hL.keyok r hp) (hL.keyok q hq) hle hP.2).1.symm hne
        · have : keyEqB q.1 p.1 = false := by
            cases e : keyEqB q.1 p.1
            · rfl
            · exact absurd (keyEqB_iff.mp e) hne
          simp [above, this, hle]
        · simp [above, keyEqB_iff.mpr (KeyEq.refl _)]
      obtain ⟨q2, hq2, hu, hle2⟩ := ih q hq (by omega)
      exact ⟨q2, hq2, hu, ConLeche.Level.pieceLe_trans (hL.nozero p hp) hle hle2⟩
    · refine ⟨p, hp, fun q hq hne => ?_, ConLeche.Level.pieceLe_refl _ _⟩
      cases hb : pieceLe p.1 p.2 q.1 q.2
      · rfl
      · exact absurd ⟨q, hq, hne, hb⟩ hd

/-- An undominated piece of `a` is, up to `KeyEq`, an undominated piece of `b` when `a` and `b`
have the same value everywhere. -/
theorem minimize_someK {La Lb : List (Key × Nat)} (hoa : NFOK La) (hob : NFOK Lb)
    (hab : ∀ φ, evalList φ La = evalList φ Lb) {p : Key × Nat} (hp : p ∈ La)
    (hu : UndomK La p) : ∃ q ∈ Lb, UndomK Lb q ∧ KeyEq q.1 p.1 ∧ q.2 = p.2 := by
  obtain ⟨q, hq, hle⟩ := ConLeche.Level.exists_pieceLe (hoa.nozero p hp) (b := Lb) fun φ => by
    rw [← hab]; exact ConLeche.Level.le_evalList_of_mem hp φ
  obtain ⟨q2, hq2, hu2, hle2⟩ := exists_maxK hob hq
  obtain ⟨q3, hq3, hle3⟩ := ConLeche.Level.exists_pieceLe (hob.nozero q2 hq2) (b := La) fun φ => by
    rw [hab]; exact ConLeche.Level.le_evalList_of_mem hq2 φ
  have h13 := ConLeche.Level.pieceLe_trans (hoa.nozero p hp)
    (ConLeche.Level.pieceLe_trans (hoa.nozero p hp) hle hle2) hle3
  have hkey : KeyEq q3.1 p.1 := by
    refine Classical.byContradiction fun hne => ?_
    rw [hu q3 hq3 hne] at h13; cases h13
  have e := hoa.key_unique hq3 hp hkey
  subst e
  obtain ⟨e1, e2⟩ := pieceLe_antisymmK (hob.keyok q2 hq2) (hoa.keyok q3 hp) hle3
    (ConLeche.Level.pieceLe_trans (hoa.nozero q3 hp) hle hle2)
  exact ⟨q2, hq2, hu2, e1, e2⟩

/-- If every undominated piece of `a` is, up to `KeyEq`, a piece of `b`, then `a` is below `b`
everywhere. -/
theorem evalList_le_of_undom {La Lb : List (Key × Nat)} (hoa : NFOK La)
    (h : ∀ p ∈ La, UndomK La p → ∃ q ∈ Lb, KeyEq q.1 p.1 ∧ q.2 = p.2) (φ : Name → Nat) :
    evalList φ La ≤ evalList φ Lb := by
  refine ConLeche.Level.evalList_le_iff.mpr fun p hp => ?_
  obtain ⟨p2, hp2, hu, hle⟩ := exists_maxK hoa hp
  obtain ⟨q, hq, hk, he⟩ := h p2 hp2 hu
  refine Nat.le_trans (ConLeche.Level.pieceLe_sound hle φ) ?_
  rw [← he, ← pieceEval_congr hk]
  exact ConLeche.Level.le_evalList_of_mem hq φ

/-- **The canonical forms decide equality**: for `NFOK` lists, the minimised lists agree as sets
up to `KeyEq` exactly when the lists agree everywhere. -/
theorem canon_eq_iff {La Lb : List (Key × Nat)} (hoa : NFOK La) (hob : NFOK Lb) :
    (allInA (minA La) (minA Lb) && allInA (minA Lb) (minA La)) = true ↔
      ∀ φ, evalList φ La = evalList φ Lb := by
  rw [Bool.and_eq_true, allInA_iff, allInA_iff]
  constructor
  · rintro ⟨h1, h2⟩ φ
    refine Nat.le_antisymm (evalList_le_of_undom hoa (fun p hp hu => ?_) φ)
      (evalList_le_of_undom hob (fun p hp hu => ?_) φ)
    · obtain ⟨q, hq, hk⟩ := h1 p (mem_minA.mpr ⟨hp, hu⟩)
      exact ⟨q, (mem_minA.mp hq).1, hk⟩
    · obtain ⟨q, hq, hk⟩ := h2 p (mem_minA.mpr ⟨hp, hu⟩)
      exact ⟨q, (mem_minA.mp hq).1, hk⟩
  · intro hab
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨hp, hu⟩ := mem_minA.mp hp
      obtain ⟨q, hq, hu2, hk⟩ := minimize_someK hoa hob hab hp hu
      exact ⟨q, mem_minA.mpr ⟨hq, hu2⟩, hk⟩
    · obtain ⟨hp, hu⟩ := mem_minA.mp hp
      obtain ⟨q, hq, hu2, hk⟩ := minimize_someK hob hoa (fun φ => (hab φ).symm) hp hu
      exact ⟨q, mem_minA.mpr ⟨hq, hu2⟩, hk⟩

/-- **`nf_keyeq` decides `KeyEq`.** -/
@[refines_part ConLeche.Level.NF.undominated "key' != key"]
theorem keyEqW_ok (hN : NameRel N) (n : Nat) {t u z : Word} {T U : Key × Nat}
    (ht : HdR N m t T) (hu : HdR N m u U) (h : keyEqW n m t u = some z) :
    z = b2w (keyEqB U.1 T.1) := by
  obtain ⟨q, g, nx, hc, hp⟩ := ht
  cases n with
  | zero => simp [keyEqW] at h
  | succ n =>
    rw [keyEqW.arm1] at h
    obtain ⟨c1, c2, -⟩ := hc.fields
    cases hp with
    | mk hq hk hb =>
      obtain ⟨q1, q2, -⟩ := hq.fields
      rw [c1, c2, q1, q2] at h
      exact keyIsW_ok hN n hu hk h

/-- **`nf_undom` is `undomB`.** -/
@[refines ConLeche.Level.NF.undominated]
theorem undomW_ok (hN : NameRel N) (n : Nat) : ∀ {cur t z : Word} {C : List (Key × Nat)}
    {T : Key × Nat}, NfR N m cur C → HdR N m t T → undomW n m cur t = some z →
    z = b2w (undomB C T) := by
  induction n with
  | zero => intro cur t z C T _ _ h; simp [undomW] at h
  | succ n ih =>
    intro cur t z C T hC ht h
    cases hC with
    | nil => rw [undomW.arm1 (hc1 := rfl)] at h; cases h; rfl
    | @cons _ q g nx Q C hc hq hC' =>
      rw [undomW.arm2 (hc1 := hc.1)] at h
      have hQ : HdR N m cur Q := ⟨q, g, nx, hc, hq⟩
      obtain ⟨c, e₁, h⟩ := bindR (undomW.k_pc_le.none ..) h
      have hc' := pleW_ok hN n ht hQ e₁
      have hnx : lvB m cur = nx := hc.fields.2.2
      by_cases c0 : c = 0
      · rw [undomW.k_pc_le.arm2 (hc1 := c0), undomW.j1.arm1, hnx] at h
        have hl : pieceLe T.1 T.2 Q.1 Q.2 = false := b2w_eq_zero.mp (hc' ▸ c0)
        rw [ih hC' ht h]
        simp [undomB, hl]
      · rw [undomW.k_pc_le.arm1 (hc1 := c0)] at h
        have hl : pieceLe T.1 T.2 Q.1 Q.2 = true := b2w_ne_zero.mp (hc' ▸ c0)
        obtain ⟨k, e₂, h⟩ := bindR (undomW.k_nf_keyeq.none ..) h
        have hk := keyEqW_ok hN n ht hQ e₂
        by_cases k0 : k = 0
        · rw [undomW.k_nf_keyeq.arm1 (hc1 := k0)] at h
          cases h
          have : keyEqB Q.1 T.1 = false := b2w_eq_zero.mp (hk ▸ k0)
          simp [undomB, hl, this, b2w]
        · rw [undomW.k_nf_keyeq.arm2 (hc1 := k0), undomW.j1.arm1, hnx] at h
          have : keyEqB Q.1 T.1 = true := b2w_ne_zero.mp (hk ▸ k0)
          rw [ih hC' ht h]
          simp [undomB, hl, this]

/-- **`nf_min` is `minA`** (`nf_min(m, cur)` filters the suffix `cur` by `m`'s pieces). -/
@[refines ConLeche.Level.NF.minimize]
theorem minW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {mp cur r : Word}
    {M C : List (Key × Nat)}, NfR N m mp M → NfR N m cur C → minW n m mp cur = some (r, m') →
    HeapExt m m' ∧ NfR N m' r (C.filter (undomB M)) := by
  induction n with
  | zero => intro m m' mp cur r M C _ _ h; simp [minW] at h
  | succ n ih =>
    intro m m' mp cur r M C hM hC h
    cases hC with
    | nil =>
      rw [minW.arm1 (hc1 := rfl)] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨HeapExt.refl _, by simpa using NfR.nil⟩
    | @cons _ q g nx Q C hc hq hC' =>
      rw [minW.arm2 (hc1 := hc.1)] at h
      obtain ⟨c1, c2, c3⟩ := hc.fields
      rw [c1, c2, c3] at h
      obtain ⟨r', m₁, e₁, h⟩ := bindK (minW.k_nf_min.none ..) h
      rw [minW.k_nf_min.arm1] at h
      obtain ⟨he₁, hr'⟩ := ih hM hC' e₁
      obtain ⟨z, e₂, h⟩ := bindR (minW.k_nf_undom.none ..) h
      have hz := undomW_ok hN n (hM.mono he₁) (HdR.mono he₁ ⟨q, g, nx, hc, hq⟩) e₂
      by_cases z0 : z = 0
      · rw [minW.k_nf_undom.arm1 (hc1 := z0)] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have : undomB M Q = false := b2w_eq_zero.mp (hz ▸ z0)
        exact ⟨he₁, by simpa [List.filter_cons, this] using hr'⟩
      · rw [minW.k_nf_undom.arm2 (hc1 := z0)] at h
        have : undomB M Q = true := b2w_ne_zero.mp (hz ▸ z0)
        obtain ⟨he₂, hr⟩ := cell_mk h
        refine ⟨he₁.trans he₂, ?_⟩
        simp only [List.filter_cons, this, ↓reduceIte]
        exact .cons hr ((hq.mono he₁).mono he₂) (hr'.mono he₂)

/-- The offset word of a normal form's head cell. -/
theorem hd_off {t : Word} {T : Key × Nat} (ht : HdR N m t T) : (lvB m (lvG m t)).toNat = T.2 := by
  obtain ⟨q, g, nx, hc, hp⟩ := ht
  cases hp with
  | mk hq _ _ => rw [hc.fields.1, hq.fields.2.2]

/-- **`nf_has`**: a piece of `b` at `t`'s key with its offset. -/
@[refines_part ConLeche.Level.NF.canon "has"]
theorem nfHasW_ok (hN : NameRel N) (n : Nat) : ∀ {b t z : Word} {B : List (Key × Nat)}
    {T : Key × Nat}, NfR N m b B → HdR N m t T → nfHasW n m b t = some z →
    z = b2w (B.any fun q => keyEqB q.1 T.1 && q.2 == T.2) := by
  induction n with
  | zero => intro b t z B T _ _ h; simp [nfHasW] at h
  | succ n ih =>
    intro b t z B T hB ht h
    cases hB with
    | nil => rw [nfHasW.arm1 (hc1 := rfl)] at h; cases h; rfl
    | @cons _ q g nx Q B hc hq hB' =>
      rw [nfHasW.arm2 (hc1 := hc.1)] at h
      have hQ : HdR N m b Q := ⟨q, g, nx, hc, hq⟩
      obtain ⟨c, e₁, h⟩ := bindR (nfHasW.k_nf_keyeq.none ..) h
      have hk := keyEqW_ok hN n ht hQ e₁
      have hnx : lvB m b = nx := hc.fields.2.2
      by_cases c0 : c = 0
      · rw [nfHasW.k_nf_keyeq.arm3 (hc1 := c0), nfHasW.j1.arm1, hnx] at h
        have : keyEqB Q.1 T.1 = false := b2w_eq_zero.mp (hk ▸ c0)
        rw [ih hB' ht h]
        simp [this]
      · have hke : keyEqB Q.1 T.1 = true := b2w_ne_zero.mp (hk ▸ c0)
        have hoff : lvB m (lvG m b) = lvB m (lvG m t) ↔ Q.2 = T.2 := by
          rw [← hd_off hQ, ← hd_off ht]; exact ⟨congrArg _, UInt64.toNat_inj.mp⟩
        by_cases ek : lvB m (lvG m b) = lvB m (lvG m t)
        · rw [nfHasW.k_nf_keyeq.arm1 (hc1 := c0) (hc2 := ek)] at h
          cases h
          simp [hke, hoff.mp ek, b2w]
        · rw [nfHasW.k_nf_keyeq.arm2 (hc1 := c0) (hc2 := ek), nfHasW.j1.arm1, hnx] at h
          rw [ih hB' ht h]
          have : (Q.2 == T.2) = false := by simpa using fun e => ek (hoff.mpr e)
          simp [hke, this]

/-- **`nf_all_in` is `allInA`.** -/
@[refines_part ConLeche.Level.NF.canon "all in"]
theorem allInW_ok (hN : NameRel N) (n : Nat) : ∀ {a b z : Word} {A B : List (Key × Nat)},
    NfR N m a A → NfR N m b B → allInW n m a b = some z → z = b2w (allInA A B) := by
  induction n with
  | zero => intro a b z A B _ _ h; simp [allInW] at h
  | succ n ih =>
    intro a b z A B hA hB h
    cases hA with
    | nil => rw [allInW.arm1 (hc1 := rfl)] at h; cases h; rfl
    | @cons _ q g nx P A hc hq hA' =>
      rw [allInW.arm2 (hc1 := hc.1)] at h
      obtain ⟨c, e₁, h⟩ := bindR (allInW.k_nf_has.none ..) h
      have hc' := nfHasW_ok hN n hB ⟨q, g, nx, hc, hq⟩ e₁
      by_cases c0 : c = 0
      · rw [allInW.k_nf_has.arm1 (hc1 := c0)] at h
        cases h
        have : (B.any fun q => keyEqB q.1 P.1 && q.2 == P.2) = false := b2w_eq_zero.mp (hc' ▸ c0)
        simp [allInA, this, b2w]
      · rw [allInW.k_nf_has.arm2 (hc1 := c0), hc.fields.2.2] at h
        have : (B.any fun q => keyEqB q.1 P.1 && q.2 == P.2) = true := b2w_ne_zero.mp (hc' ▸ c0)
        rw [ih hA' hB h]
        simp only [allInA, List.all_cons, this, Bool.true_and]

end L.Arena
