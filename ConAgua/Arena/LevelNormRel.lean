module

public import ConAgua.Arena.LevelNorm
public import ConAgua.Arena.LevelHeapRel
public import ConAgua.Arena.LpCol
import ConAgua.Census.Attr
public import ConLeche.Kernel.Level
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop

@[expose] public section

/-!
# The normal form and the domination refine con-leche's

Under the decoder `LvR` (`LevelHeapRel.lean`) and the decoders of this file for what
`LevelNorm.lean` builds on the heap: `GdR` (a guard), `PcR` (a piece and its guard), `PsR` (a
piece list). By induction on the L fuel:

* `hasW_ok`, `subW_ok`, `subcW_ok`: `List.contains`, `subsetNames`, `subsetNames` of a cons;
* `agW_ok`, `acW_ok`: `addGuard`, `addConst`;
* `normW_ok`: `lv_norm(l, g, k, acc)` is `normAux L G k A`;
* `pleW_ok`, `panyW_ok`, `pallW_ok`: `Guarded.le`, `any`, `normLe`.

Every allocation only grows the heap (`HeapExt`), so the decoders carry over (`….mono`).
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

/-! ## The decoders -/

/-- **A guard**: `p` is the list of names `G`. -/
inductive GdR (N : Word → Name → Prop) (m : Mem) : Word → List Name → Prop
  | nil : GdR N m 0 []
  | cons {p x nx c : Word} {X : Name} {G : List Name} :
      Cell m p x nx c → N x X → GdR N m nx G → GdR N m p (X :: G)

/-- **A piece**: the node `q`, with the guard `g`, is the piece `t`. -/
inductive PcR (N : Word → Name → Prop) (m : Mem) : Word → Word → Guarded → Prop
  | const {q g x k : Word} {G : List Name} :
      Cell m q 0 x k → GdR N m g G → k.toNat ≤ 2 ^ 62 → PcR N m q g (.const G k.toNat)
  | var {q g x k : Word} {G : List Name} {X : Name} :
      Cell m q 1 x k → N x X → GdR N m g G → k.toNat ≤ 2 ^ 62 → PcR N m q g (.var G X k.toNat)

/-- **A piece list**: `p` is the list of pieces `ts`. -/
inductive PsR (N : Word → Name → Prop) (m : Mem) : Word → List Guarded → Prop
  | nil : PsR N m 0 []
  | cons {p q g nx : Word} {t : Guarded} {ts : List Guarded} :
      Cell m p q g nx → PcR N m q g t → PsR N m nx ts → PsR N m p (t :: ts)

theorem GdR.mono (he : HeapExt m m') {p : Word} {G : List Name} (h : GdR N m p G) :
    GdR N m' p G := by
  induction h with
  | nil => exact .nil
  | cons hc hx _ ih => exact .cons (hc.mono he) hx ih

theorem PcR.mono (he : HeapExt m m') {q g : Word} {t : Guarded} (h : PcR N m q g t) :
    PcR N m' q g t := by
  cases h with
  | const hc hg hk => exact .const (hc.mono he) (hg.mono he) hk
  | var hc hx hg hk => exact .var (hc.mono he) hx (hg.mono he) hk

theorem PsR.mono (he : HeapExt m m') {p : Word} {ts : List Guarded} (h : PsR N m p ts) :
    PsR N m' p ts := by
  induction h with
  | nil => exact .nil
  | cons hc ht _ ih => exact .cons (hc.mono he) (ht.mono he) ih

/-! ## Guards -/

theorem name_beq (hN : NameRel N) {x y : Word} {X Y : Name} (hx : N x X) (hy : N y Y) :
    (x = y) ↔ (X = Y) :=
  ⟨fun e => hN.fn _ _ _ (e ▸ hx) hy, fun e => hN.inj _ _ _ hx (e ▸ hy)⟩

/-- **`lg_has` is `contains`.** -/
@[refines_part ConLeche.Level.addGuard "contains"]
theorem hasW_ok (hN : NameRel N) (n : Nat) : ∀ (g x z : Word) (G : List Name) (X : Name),
    GdR N m g G → N x X → hasW n m g x = some z → z = b2w (G.contains X) := by
  induction n with
  | zero => intro g x z G X _ _ h; simp [hasW] at h
  | succ n ih =>
    intro g x z G X hg hx h
    rw [hasW.eq_2] at h
    cases hg with
    | nil => simp at h; subst h; rfl
    | @cons _ y ny c Y G hc hy hG =>
      obtain ⟨hg1, hg2, -⟩ := hc.fields
      simp only [hc.1, ↓reduceIte, hg1, hg2] at h
      by_cases e : y = x
      · simp only [e, ↓reduceIte, Option.some.injEq] at h; subst h
        have := (name_beq hN hy hx).1 e
        simp [this, b2w]
      · simp only [e, ↓reduceIte] at h
        have hne : Y ≠ X := fun h' => e ((name_beq hN hy hx).2 h')
        rw [ih _ _ _ _ _ hG hx h]
        have hb : (X == Y) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
        simp only [List.contains_cons, hb, Bool.false_or]

/-- **`lg_sub` is `subsetNames`.** -/
@[refines ConLeche.Level.subsetNames]
theorem subW_ok (hN : NameRel N) (n : Nat) : ∀ (h g z : Word) (H G : List Name),
    GdR N m h H → GdR N m g G → subW n m h g = some z → z = b2w (subsetNames H G) := by
  induction n with
  | zero => intro h g z H G _ _ e; simp [subW] at e
  | succ n ih =>
    intro h g z H G hh hg e
    rw [subW.eq_2] at e
    cases hh with
    | nil => simp at e; subst e; rfl
    | @cons _ y ny c Y H hc hy hH =>
      obtain ⟨hg1, hg2, -⟩ := hc.fields
      simp only [hc.1, ↓reduceIte, hg1, hg2] at e
      cases ec : hasW n m g y with
      | none => rw [ec, subW.k_lg_has.eq_1] at e; cases e
      | some c' =>
        rw [ec, subW.k_lg_has.eq_2] at e
        have hc' := hasW_ok hN n _ _ _ _ _ hg hy ec
        by_cases c0 : c' = 0
        · simp only [c0, ↓reduceIte, Option.some.injEq] at e; subst e
          subst c0
          have : G.contains Y = false := by revert hc'; cases G.contains Y <;> simp [b2w]
          simp only [subsetNames, List.all_cons, this, Bool.false_and]; rfl
        · simp only [c0, ↓reduceIte] at e
          have : G.contains Y = true := by revert hc' c0; cases G.contains Y <;> simp [b2w]
          rw [ih _ _ _ _ _ hH hg e]
          simp only [subsetNames, List.all_cons, this, Bool.true_and]

/-- **`lg_sub_cons` is `subsetNames` of a cons.** -/
@[refines_part ConLeche.Level.Guarded.le "subsetNames h (x :: g)"]
theorem subcW_ok (hN : NameRel N) (n : Nat) : ∀ (h x g z : Word) (H G : List Name) (X : Name),
    GdR N m h H → N x X → GdR N m g G → subcW n m h x g = some z →
      z = b2w (subsetNames H (X :: G)) := by
  induction n with
  | zero => intro h x g z H G X _ _ _ e; simp [subcW] at e
  | succ n ih =>
    intro h x g z H G X hh hx hg e
    rw [subcW.eq_2] at e
    cases hh with
    | nil => simp at e; subst e; rfl
    | @cons _ y ny c Y H hc hy hH =>
      obtain ⟨hg1, hg2, -⟩ := hc.fields
      simp only [hc.1, ↓reduceIte, hg1, hg2] at e
      by_cases e₁ : y = x
      · simp only [e₁, ne_eq, not_true_eq_false, ↓reduceIte, subcW.j1.eq_1] at e
        have hYX := (name_beq hN hy hx).1 e₁
        rw [ih _ _ _ _ _ _ _ hH hx hg e]
        simp only [subsetNames, List.all_cons, List.contains_cons, hYX, beq_self_eq_true,
          Bool.true_or, Bool.true_and]
      · simp only [ne_eq, e₁, not_false_eq_true, ↓reduceIte] at e
        have hne : Y ≠ X := fun h' => e₁ ((name_beq hN hy hx).2 h')
        cases ec : hasW n m g y with
        | none => rw [ec, subcW.k_lg_has.eq_1] at e; cases e
        | some c' =>
          rw [ec, subcW.k_lg_has.eq_2] at e
          have hc' := hasW_ok hN n _ _ _ _ _ hg hy ec
          by_cases c0 : c' = 0
          · simp only [c0, ↓reduceIte, Option.some.injEq] at e; subst e
            subst c0
            have : G.contains Y = false := by revert hc'; cases G.contains Y <;> simp [b2w]
            have hb : (Y == X) = false := beq_eq_false_iff_ne.mpr hne
            simp only [subsetNames, List.all_cons, List.contains_cons, hb, this, Bool.or_self,
              Bool.false_and]; rfl
          · simp only [c0, ↓reduceIte, subcW.j1.eq_1] at e
            have : G.contains Y = true := by revert hc' c0; cases G.contains Y <;> simp [b2w]
            rw [ih _ _ _ _ _ _ _ hH hx hg e]
            simp only [subsetNames, List.all_cons, List.contains_cons, this, Bool.or_true,
              Bool.true_and]

/-- **`lg_add_guard` is `addGuard`.** -/
@[refines ConLeche.Level.addGuard]
theorem agW_ok (hN : NameRel N) (n : Nat) (x g r : Word) (X : Name) (G : List Name)
    (hx : N x X) (hg : GdR N m g G) (h : agW n m x g = some (r, m')) :
    HeapExt m m' ∧ GdR N m' r (addGuard X G) := by
  cases n with
  | zero => simp [agW] at h
  | succ n =>
    rw [agW.eq_2] at h
    cases ec : hasW n m g x with
    | none => rw [ec, agW.k_lg_has.eq_1] at h; cases h
    | some c =>
      rw [ec, agW.k_lg_has.eq_2] at h
      have hc := hasW_ok hN n _ _ _ _ _ hg hx ec
      by_cases c0 : c = 0
      · subst c0
        simp only [ne_eq, not_true_eq_false, ↓reduceIte] at h
        have : G.contains X = false := by revert hc; cases G.contains X <;> simp [b2w]
        obtain ⟨he, hr⟩ := cell_mk h
        exact ⟨he, by simp only [addGuard, this]; exact .cons hr hx (hg.mono he)⟩
      · simp only [ne_eq, c0, not_false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have : G.contains X = true := by revert hc c0; cases G.contains X <;> simp [b2w]
        exact ⟨HeapExt.refl _, by simp only [addGuard, this, ↓reduceIte]; exact hg⟩

/-! ## The normal form -/

/-- **`lg_add_const` is `addConst`.** -/
@[refines ConLeche.Level.addConst]
theorem acW_ok (g k acc r : Word) (G : List Name) (A : List Guarded) (hg : GdR N m g G)
    (hk : k.toNat ≤ 2 ^ 62) (ha : PsR N m acc A) (h : acW m g k acc = some (r, m')) :
    HeapExt m m' ∧ PsR N m' r (addConst G k.toNat A) := by
  rw [acW.eq_1] at h
  by_cases k0 : k = 0
  · subst k0; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨HeapExt.refl _, by simp [addConst]; exact ha⟩
  · simp only [k0, ↓reduceIte] at h
    cases e₁ : lhMkW m 0 0 k with
    | none => rw [e₁, acW.k_lh_mk.eq_1] at h; cases h
    | some w =>
      obtain ⟨q, m₁⟩ := w
      rw [e₁, acW.k_lh_mk.eq_2] at h
      obtain ⟨he₁, hq⟩ := cell_mk e₁
      obtain ⟨he₂, hr⟩ := cell_mk h
      have hk0 : k.toNat ≠ 0 := fun e => k0 (UInt64.toNat_inj.mp (by simpa using e))
      refine ⟨he₁.trans he₂, ?_⟩
      simp only [addConst, hk0, ↓reduceIte]
      exact .cons hr ((PcR.const hq (hg.mono he₁) hk).mono he₂) ((ha.mono he₁).mono he₂)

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

/-- **`lv_norm` is `normAux`.** -/
@[refines ConLeche.Level.normAux]
theorem normW_ok (hN : NameRel N) (n : Nat) : ∀ (m m' : Mem) (l g k acc r : Word) (L : Level)
    (G : List Name) (A : List Guarded), LvR N m l L → GdR N m g G → k.toNat ≤ 2 ^ 62 →
    PsR N m acc A → normW n m l g k acc = some (r, m') →
    HeapExt m m' ∧ PsR N m' r (normAux L G k.toNat A) := by
  induction n with
  | zero => intro m m' l g k acc r L G A _ _ _ _ h; simp [normW] at h
  | succ n ih =>
    intro m m' l g k acc r L G A hl hg hk ha h
    rw [normW.eq_2] at h
    cases hl with
    | zero hv =>
      simp only [(lv_fields hv).1, ↓reduceIte] at h
      obtain ⟨he, hr⟩ := acW_ok _ _ _ _ _ _ hg hk ha h
      exact ⟨he, by simp only [normAux]; exact hr⟩
    | succ hv hu =>
      obtain ⟨g1, a1, -⟩ := lv_fields hv
      simp only [g1, a1] at h
      by_cases hk62 : k >>> 62 = 0
      · simp only [hk62] at h
        simp at h
        obtain ⟨e1, hk1⟩ := succ_off hk62
        obtain ⟨he, hr⟩ := ih _ _ _ _ _ _ _ _ _ _ hu hg hk1 ha h
        exact ⟨he, by simp only [normAux]; rw [← e1]; exact hr⟩
      · simp [hk62] at h
    | max hv hu hv' =>
      obtain ⟨g1, a1, b1⟩ := lv_fields hv
      simp only [g1, a1, b1] at h
      simp at h
      obtain ⟨x₁, m₁, e₁, h⟩ := bindK (normW.k_lv_norm.none ..) h
      rw [normW.k_lv_norm.arm1] at h
      obtain ⟨he₁, hx₁⟩ := ih _ _ _ _ _ _ _ _ _ _ hu hg hk ha e₁
      obtain ⟨he₂, hr⟩ := ih _ _ _ _ _ _ _ _ _ _ (hv'.mono he₁) (hg.mono he₁) hk hx₁ h
      exact ⟨he₁.trans he₂, by simp only [normAux]; exact hr⟩
    | param hv hx =>
      obtain ⟨g1, a1, -⟩ := lv_fields hv
      simp only [g1, a1] at h
      simp at h
      obtain ⟨x₁, m₁, e₁, h⟩ := bindK (normW.k_lg_add_const.none ..) h
      rw [normW.k_lg_add_const.arm1] at h
      obtain ⟨y, m₂, e₂, h⟩ := bindK (normW.k_lh_mk.none ..) h
      rw [normW.k_lh_mk.arm1] at h
      obtain ⟨he₁, hx₁⟩ := acW_ok _ _ _ _ _ _ hg hk ha e₁
      obtain ⟨he₂, hy⟩ := cell_mk e₂
      obtain ⟨he₃, hr⟩ := cell_mk h
      refine ⟨(he₁.trans he₂).trans he₃, ?_⟩
      simp only [normAux]
      exact .cons hr ((PcR.var hy hx ((hg.mono he₁).mono he₂) hk).mono he₃)
        ((hx₁.mono he₂).mono he₃)
    | imax hv hu hw =>
      obtain ⟨g1, a1, b1⟩ := lv_fields hv
      simp only [g1, a1, b1] at h
      simp at h
      cases hw with
      | zero hv₂ =>
        simp only [(lv_fields hv₂).1, ↓reduceIte] at h
        obtain ⟨he, hr⟩ := acW_ok _ _ _ _ _ _ hg hk ha h
        exact ⟨he, by simp only [normAux]; exact hr⟩
      | succ hv₂ hw' =>
        obtain ⟨g2, a2, -⟩ := lv_fields hv₂
        simp only [g2, a2] at h
        by_cases hk62 : k >>> 62 = 0
        · simp [hk62] at h
          obtain ⟨e1, hk1⟩ := succ_off hk62
          obtain ⟨x₁, m₁, e₁, h⟩ := bindK (normW.k_lv_norm_2.none ..) h
          rw [normW.k_lv_norm_2.arm1] at h
          obtain ⟨he₁, hx₁⟩ := ih _ _ _ _ _ _ _ _ _ _ hu hg hk ha e₁
          obtain ⟨he₂, hr⟩ := ih _ _ _ _ _ _ _ _ _ _ (hw'.mono he₁) (hg.mono he₁) hk1 hx₁ h
          exact ⟨he₁.trans he₂, by simp only [normAux]; rw [← e1]; exact hr⟩
        · simp [hk62] at h
      | max hv₂ hw₁ hw₂ =>
        obtain ⟨g2, a2, b2⟩ := lv_fields hv₂
        simp only [g2, a2, b2] at h
        simp at h
        obtain ⟨y₁, m₁, e₁, h⟩ := bindK (normW.k_lh_mk_2.none ..) h
        rw [normW.k_lh_mk_2.arm1] at h
        obtain ⟨x₂, m₂, e₂, h⟩ := bindK (normW.k_lv_norm_3.none ..) h
        rw [normW.k_lv_norm_3.arm1] at h
        obtain ⟨y₃, m₃, e₃, h⟩ := bindK (normW.k_lh_mk_3.none ..) h
        rw [normW.k_lh_mk_3.arm1] at h
        obtain ⟨he₁, hy₁⟩ := mk_imax e₁ hu hw₁
        obtain ⟨he₂, hx₂⟩ := ih _ _ _ _ _ _ _ _ _ _ hy₁ (hg.mono he₁) hk (ha.mono he₁) e₂
        obtain ⟨he₃, hy₃⟩ := mk_imax e₃ ((hu.mono he₁).mono he₂) ((hw₂.mono he₁).mono he₂)
        obtain ⟨he₄, hr⟩ := ih _ _ _ _ _ _ _ _ _ _ hy₃ ((hg.mono he₁).mono he₂ |>.mono he₃) hk
          (hx₂.mono he₃) h
        exact ⟨((he₁.trans he₂).trans he₃).trans he₄, by simp only [normAux]; exact hr⟩
      | imax hv₂ hw₁ hw₂ =>
        obtain ⟨g2, a2, b2⟩ := lv_fields hv₂
        simp only [g2, a2, b2] at h
        simp at h
        obtain ⟨y₁, m₁, e₁, h⟩ := bindK (normW.k_lh_mk_4.none ..) h
        rw [normW.k_lh_mk_4.arm1] at h
        obtain ⟨y₂, m₂, e₂, h⟩ := bindK (normW.k_lh_mk_5.none ..) h
        rw [normW.k_lh_mk_5.arm1] at h
        obtain ⟨he₁, hy₁⟩ := mk_max e₁ hu hw₁
        obtain ⟨he₂, hy₂⟩ := mk_imax e₂ hy₁ (hw₂.mono he₁)
        obtain ⟨he₃, hr⟩ := ih _ _ _ _ _ _ _ _ _ _ hy₂ ((hg.mono he₁).mono he₂) hk
          ((ha.mono he₁).mono he₂) h
        exact ⟨(he₁.trans he₂).trans he₃, by simp only [normAux]; exact hr⟩
      | param hv₂ hx =>
        obtain ⟨g2, a2, -⟩ := lv_fields hv₂
        simp only [g2, a2] at h
        simp at h
        obtain ⟨x₁, m₁, e₁, h⟩ := bindK (normW.k_lg_add_const_2.none ..) h
        rw [normW.k_lg_add_const_2.arm1] at h
        obtain ⟨y₂, m₂, e₂, h⟩ := bindK (normW.k_lh_mk_6.none ..) h
        rw [normW.k_lh_mk_6.arm1] at h
        obtain ⟨x₃, m₃, e₃, h⟩ := bindK (normW.k_lh_mk_7.none ..) h
        rw [normW.k_lh_mk_7.arm1] at h
        obtain ⟨g₄, m₄, e₄, h⟩ := bindK (normW.k_lg_add_guard.none ..) h
        rw [normW.k_lg_add_guard.arm1] at h
        obtain ⟨he₁, hx₁⟩ := acW_ok _ _ _ _ _ _ hg hk ha e₁
        obtain ⟨he₂, hy₂⟩ := cell_mk e₂
        obtain ⟨he₃, hx₃⟩ := cell_mk e₃
        have hg₂ := (hg.mono he₁).mono he₂
        have hp : PsR N m₃ x₃ (.var G _ k.toNat :: addConst G k.toNat A) :=
          .cons hx₃ ((PcR.var hy₂ hx hg₂ hk).mono he₃) ((hx₁.mono he₂).mono he₃)
        obtain ⟨he₄, hg₄⟩ := agW_ok hN n _ _ _ _ _ hx (hg₂.mono he₃) e₄
        obtain ⟨he₅, hr⟩ := ih _ _ _ _ _ _ _ _ _ _ (((hu.mono he₁).mono he₂).mono he₃ |>.mono he₄)
          hg₄ hk (hp.mono he₄) h
        exact ⟨(((he₁.trans he₂).trans he₃).trans he₄).trans he₅,
          by simp only [normAux]; exact hr⟩

/-! ## Domination -/

/-- The head of a piece list: the cell `t` holds the piece `T`. -/
def HdR (N : Word → Name → Prop) (m : Mem) (t : Word) (T : Guarded) : Prop :=
  ∃ q g nx, Cell m t q g nx ∧ PcR N m q g T

theorem PsR.head {p : Word} {T : Guarded} {ts : List Guarded} (h : PsR N m p (T :: ts)) :
    HdR N m p T := by
  cases h with
  | cons hc ht _ => exact ⟨_, _, _, hc, ht⟩

theorem off_lt {a b : Word} : a < b ↔ a.toNat < b.toNat := UInt64.lt_iff_toNat_lt

theorem off_succ_lt {a b : Word} (ha : a.toNat ≤ 2 ^ 62) : a + 1 < b ↔ a.toNat + 1 < b.toNat := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; simp; omega

/-- **`pc_le` is `Guarded.le`.** -/
@[refines ConLeche.Level.Guarded.le]
theorem pleW_ok (hN : NameRel N) (n : Nat) {t u z : Word} {T U : Guarded} (ht : HdR N m t T)
    (hu : HdR N m u U) (h : pleW n m t u = some z) : z = b2w (T.le U) := by
  obtain ⟨pt, gt, nt, ct, ht⟩ := ht
  obtain ⟨pu, gu, nu, cu, hu⟩ := hu
  cases n with
  | zero => simp [pleW] at h
  | succ n =>
    rw [pleW.eq_2] at h
    obtain ⟨t1, t2, -⟩ := ct.fields
    obtain ⟨u1, u2, -⟩ := cu.fields
    simp only [t1, t2, u1, u2] at h
    cases ht with
    | @const xt kt G cq hG hkt =>
      obtain ⟨q1, q2, q3⟩ := cq.fields
      cases hu with
      | @const xu ku H cr hH hku =>
        obtain ⟨r1, r2, r3⟩ := cr.fields
        simp only [q1, q3, r1, r3, ↓reduceIte, off_lt] at h
        by_cases c : ku.toNat < kt.toNat
        · simp only [c, ↓reduceIte, Option.some.injEq] at h; subst h
          simp [Guarded.le, Nat.not_le.mpr c, b2w]
        · simp only [c, ↓reduceIte] at h
          rw [subW_ok hN n _ _ _ _ _ hH hG h]
          simp [Guarded.le, Nat.not_lt.mp c]
      | @var xu ku H Y cr hy hH hku =>
        obtain ⟨r1, r2, r3⟩ := cr.fields
        simp only [q1, q3, r1, r2, r3, ↓reduceIte, off_succ_lt hku] at h
        simp at h
        by_cases c : ku.toNat + 1 < kt.toNat
        · simp only [c, ↓reduceIte, Option.some.injEq] at h; subst h
          simp [Guarded.le, b2w]; omega
        · simp only [c, ↓reduceIte] at h
          obtain ⟨c', e₁, h⟩ := (by
            cases e : hasW n m gt xu with
            | none => rw [e, pleW.k_lg_has.eq_1] at h; cases h
            | some c' => exact ⟨c', rfl, by rw [e] at h; exact h⟩ :
              ∃ c', hasW n m gt xu = some c' ∧ pleW.k_lg_has n gt gu m (some c') = some z)
          rw [pleW.k_lg_has.eq_2] at h
          have hc := hasW_ok hN n _ _ _ _ _ hG hy e₁
          have hle : kt.toNat ≤ ku.toNat + 1 := by omega
          by_cases c0 : c' = 0
          · simp only [c0, ↓reduceIte, Option.some.injEq] at h; subst h; subst c0
            have : G.contains Y = false := by revert hc; cases G.contains Y <;> simp [b2w]
            have hm : Y ∉ G := by simpa using this
            simp [Guarded.le, hm, b2w]
          · simp only [c0, ↓reduceIte] at h
            have : G.contains Y = true := by revert hc c0; cases G.contains Y <;> simp [b2w]
            have hm : Y ∈ G := by simpa using this
            rw [subW_ok hN n _ _ _ _ _ hH hG h]
            simp [Guarded.le, hm, hle]
    | @var xt kt G X cq hx hG hkt =>
      obtain ⟨q1, q2, q3⟩ := cq.fields
      cases hu with
      | @const xu ku H cr hH hku =>
        obtain ⟨r1, r2, r3⟩ := cr.fields
        simp only [q1, r1, ↓reduceIte] at h
        simp at h; subst h; rfl
      | @var xu ku H Y cr hy hH hku =>
        obtain ⟨r1, r2, r3⟩ := cr.fields
        simp only [q1, q2, q3, r1, r2, r3, off_lt] at h
        simp at h
        by_cases c : xt ≠ xu ∨ ku.toNat < kt.toNat
        · simp only [c, ↓reduceIte, Option.some.injEq] at h; subst h
          rcases c with c | c
          · have : X ≠ Y := fun e => c ((name_beq hN hx hy).2 e)
            simp [Guarded.le, this, b2w]
          · simp [Guarded.le, Nat.not_le.mpr c, b2w]
        · simp only [c, ↓reduceIte] at h
          simp only [ne_eq, not_or, Decidable.not_not, Nat.not_lt] at c
          have hXY := (name_beq hN hx hy).1 c.1
          rw [subcW_ok hN n _ _ _ _ _ _ _ hH hx hG h]
          simp [Guarded.le, hXY, c.2]

/-- **`pc_any` is `any (Guarded.le t)`.** -/
@[refines_part ConLeche.Level.normLe "b.any t.le"]
theorem panyW_ok (hN : NameRel N) (n : Nat) : ∀ (t b z : Word) (T : Guarded) (B : List Guarded),
    HdR N m t T → PsR N m b B → panyW n m t b = some z → z = b2w (B.any T.le) := by
  induction n with
  | zero => intro t b z T B _ _ h; simp [panyW] at h
  | succ n ih =>
    intro t b z T B ht hb h
    rw [panyW.eq_2] at h
    cases hb with
    | nil => simp at h; subst h; rfl
    | @cons _ q g nx U B cb hu hB =>
      simp only [cb.1, ↓reduceIte] at h
      obtain ⟨c, e₁, h⟩ := bindR (panyW.k_pc_le.none ..) h
      rw [panyW.k_pc_le.eq_2] at h
      have hc := pleW_ok hN n ht ⟨_, _, _, cb, hu⟩ e₁
      by_cases c0 : c = 0
      · simp only [c0, ne_eq, not_true_eq_false, ↓reduceIte] at h
        rw [(cb.fields).2.2] at h
        rw [ih _ _ _ _ _ ht hB h]
        have : T.le U = false := by subst c0; revert hc; cases T.le U <;> simp [b2w]
        simp [this]
      · simp only [ne_eq, c0, not_false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
        have : T.le U = true := by revert hc c0; cases T.le U <;> simp [b2w]
        simp [this, b2w]

/-- **`pc_all` is `normLe`.** -/
@[refines ConLeche.Level.normLe]
theorem pallW_ok (hN : NameRel N) (n : Nat) : ∀ (a b z : Word) (A B : List Guarded),
    PsR N m a A → PsR N m b B → pallW n m a b = some z → z = b2w (normLe A B) := by
  induction n with
  | zero => intro a b z A B _ _ h; simp [pallW] at h
  | succ n ih =>
    intro a b z A B ha hb h
    rw [pallW.eq_2] at h
    cases ha with
    | nil => simp at h; subst h; rfl
    | @cons _ q g nx T A ca ht hA =>
      simp only [ca.1, ↓reduceIte] at h
      obtain ⟨c, e₁, h⟩ := bindR (pallW.k_pc_any.none ..) h
      rw [pallW.k_pc_any.eq_2] at h
      have hc := panyW_ok hN n _ _ _ _ _ ⟨_, _, _, ca, ht⟩ hb e₁
      by_cases c0 : c = 0
      · simp only [c0, ↓reduceIte, Option.some.injEq] at h; subst h
        have : B.any T.le = false := by subst c0; revert hc; cases B.any T.le <;> simp [b2w]
        simp only [normLe, List.all_cons, this, Bool.false_and]; rfl
      · simp only [c0, ↓reduceIte] at h
        rw [(ca.fields).2.2] at h
        rw [ih _ _ _ _ _ hA hb h]
        have : B.any T.le = true := by revert hc c0; cases B.any T.le <;> simp [b2w]
        simp only [normLe, List.all_cons, this, Bool.true_and]

end L.Arena
