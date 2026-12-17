module

public import ConAgua.Arena.LevelNorm
public import ConAgua.Arena.LevelCellRel
public import ConAgua.Arena.LpCol
public import ConAgua.Arena.LevelNFSpec
-- `import all`: the proofs unfold `pieceEval`, `evalList`, `Holds` and `listLe`, which
-- `ConLeche.Verify.Level` does not expose.
import all ConLeche.Verify.Level
import ConAgua.Census.Attr
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop

@[expose] public section

/-!
# The operations on normal forms refine their list semantics

Under the decoder `LvR` (`LevelHeapRel.lean`) and the decoders of this file for what
`LevelNorm.lean` builds on the heap: `GdR` (a guard, a list of names), `KeyR` (a key given as
the words `(t, x, g)`), `PcR` (a piece and its guard), `NfR` (a normal form, a list of pieces),
`CdR` (a list of conditions), `HdR` (the head cell of a normal form). By induction on the L fuel,
each function is the list operation of `LevelNFSpec.lean` (or con-leche's own, `addCond`,
`subsetNames`, `pieceLe`, `listLe`):

* `hasW_ok`, `subW_ok`, `subcW_ok`, `geqW_ok`: `contains`, `subsetNames`, `subsetNames` of a
  cons, the same set;
* `agW_ok`, `unionGW_ok`, `eraseW_ok`: `addGuardA`, `gUnionA`, `eraseA`;
* `keyIsW_ok`, `insW_ok`, `unionW_ok`, `add1W_ok`, `succW_ok`, `extendW_ok`: `keyEqB`, `insA`,
  `unionA`, `add1A`, `succA`, `extendA`;
* `anyInW_ok`, `withoutW_ok`, `cdAddW_ok`, `condsW_ok`, `imaxGoW_ok`, `imaxW_ok`: `addCond`'s
  parts, `addCond`, `condsA`, `imaxA`;
* `pleW_ok`, `panyW_ok`, `pallW_ok`: `pieceLe`, `any`, `listLe`.

Every allocation only grows the heap (`HeapExt`), so the decoders carry over (`….mono`).
-/

namespace L.Arena

open ConLeche ConLeche.Level

variable {N : Word → Name → Prop} {m m' : Mem}

/-! ## The decoders -/

/-- **A guard**: `p` is the list of names `G`. -/
inductive GdR (N : Word → Name → Prop) (m : Mem) : Word → List Name → Prop
  | nil : GdR N m 0 []
  | cons {p x nx c : Word} {X : Name} {G : List Name} :
      Cell m p x nx c → N x X → GdR N m nx G → GdR N m p (X :: G)

/-- **A key** given as the words `(t, x, g)`: `(0, 0, g)` is a constant's, `(1, x, g)` the
parameter `x`'s. -/
inductive KeyR (N : Word → Name → Prop) (m : Mem) : Word → Word → Word → Key → Prop
  | const {g : Word} {G : List Name} : GdR N m g G → KeyR N m 0 0 g (G, none)
  | var {x g : Word} {X : Name} {G : List Name} : N x X → GdR N m g G → KeyR N m 1 x g (G, some X)

/-- **A piece**: the cell `q` (`[t, x, k]`), with the guard `g`, is the piece `(key, k)`. -/
inductive PcR (N : Word → Name → Prop) (m : Mem) : Word → Word → Key × Nat → Prop
  | mk {q g t x k : Word} {key : Key} :
      Cell m q t x k → KeyR N m t x g key → k.toNat ≤ 2 ^ 62 → PcR N m q g (key, k.toNat)

/-- **A normal form**: `p` is the list of pieces `ts`. -/
inductive NfR (N : Word → Name → Prop) (m : Mem) : Word → List (Key × Nat) → Prop
  | nil : NfR N m 0 []
  | cons {p q g nx : Word} {t : Key × Nat} {ts : List (Key × Nat)} :
      Cell m p q g nx → PcR N m q g t → NfR N m nx ts → NfR N m p (t :: ts)

/-- **A list of conditions**: `p` is the list of guards `C`. -/
inductive CdR (N : Word → Name → Prop) (m : Mem) : Word → List (List Name) → Prop
  | nil : CdR N m 0 []
  | cons {p g nx : Word} {G : List Name} {C : List (List Name)} :
      Cell m p g nx 0 → GdR N m g G → CdR N m nx C → CdR N m p (G :: C)

/-- The head of a normal form: the cell `t` holds the piece `T`. -/
def HdR (N : Word → Name → Prop) (m : Mem) (t : Word) (T : Key × Nat) : Prop :=
  ∃ q g nx, Cell m t q g nx ∧ PcR N m q g T

theorem GdR.mono (he : HeapExt m m') {p : Word} {G : List Name} (h : GdR N m p G) :
    GdR N m' p G := by
  induction h with
  | nil => exact .nil
  | cons hc hx _ ih => exact .cons (hc.mono he) hx ih

theorem KeyR.mono (he : HeapExt m m') {t x g : Word} {key : Key} (h : KeyR N m t x g key) :
    KeyR N m' t x g key := by
  cases h with
  | const hg => exact .const (hg.mono he)
  | var hx hg => exact .var hx (hg.mono he)

theorem PcR.mono (he : HeapExt m m') {q g : Word} {t : Key × Nat} (h : PcR N m q g t) :
    PcR N m' q g t := by
  cases h with
  | mk hc hk hb => exact .mk (hc.mono he) (hk.mono he) hb

theorem NfR.mono (he : HeapExt m m') {p : Word} {ts : List (Key × Nat)} (h : NfR N m p ts) :
    NfR N m' p ts := by
  induction h with
  | nil => exact .nil
  | cons hc ht _ ih => exact .cons (hc.mono he) (ht.mono he) ih

theorem CdR.mono (he : HeapExt m m') {p : Word} {C : List (List Name)} (h : CdR N m p C) :
    CdR N m' p C := by
  induction h with
  | nil => exact .nil
  | cons hc hg _ ih => exact .cons (hc.mono he) (hg.mono he) ih

theorem HdR.mono (he : HeapExt m m') {t : Word} {T : Key × Nat} (h : HdR N m t T) :
    HdR N m' t T := by
  obtain ⟨q, g, nx, hc, hp⟩ := h
  exact ⟨q, g, nx, hc.mono he, hp.mono he⟩

theorem NfR.head {p : Word} {T : Key × Nat} {ts : List (Key × Nat)} (h : NfR N m p (T :: ts)) :
    HdR N m p T := by
  cases h with
  | cons hc ht _ => exact ⟨_, _, _, hc, ht⟩

/-! ## Guards -/

/-- **`lg_has` is `contains`.** -/
@[refines_part ConLeche.Level.pieceLe "contains"]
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
@[refines_part ConLeche.Level.pieceLe "subsetNames h (x :: g)"]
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

/-- **`lg_eq` is the equality of two guards as sets.** -/
@[refines_part ConLeche.Level.NF.insertMax "the same guard"]
theorem geqW_ok (hN : NameRel N) (n : Nat) {g h z : Word} {G H : List Name} (hg : GdR N m g G)
    (hh : GdR N m h H) (e : geqW n m g h = some z) :
    z = b2w (subsetNames G H && subsetNames H G) := by
  cases n with
  | zero => simp [geqW] at e
  | succ n =>
    rw [geqW.eq_2] at e
    obtain ⟨x, e₁, e⟩ := bindR (geqW.k_lg_sub.eq_1 ..) e
    have hx := subW_ok hN n _ _ _ _ _ hg hh e₁
    rw [geqW.k_lg_sub.eq_2] at e
    by_cases x0 : x = 0
    · simp only [x0, ↓reduceIte, Option.some.injEq] at e; subst e; subst x0
      have : subsetNames G H = false := by revert hx; cases subsetNames G H <;> simp [b2w]
      simp [this, b2w]
    · simp only [x0, ↓reduceIte] at e
      have : subsetNames G H = true := by revert hx x0; cases subsetNames G H <;> simp [b2w]
      rw [subW_ok hN n _ _ _ _ _ hh hg e]; simp [this]

/-- **`lg_add_guard` is `addGuardA`.** -/
@[refines_part ConLeche.Level.condOf "guardUnion [x] g"]
theorem agW_ok (hN : NameRel N) (n : Nat) {x g r : Word} {X : Name} {G : List Name}
    (hx : N x X) (hg : GdR N m g G) (h : agW n m x g = some (r, m')) :
    HeapExt m m' ∧ GdR N m' r (addGuardA X G) := by
  cases n with
  | zero => simp [agW] at h
  | succ n =>
    rw [agW.eq_2] at h
    obtain ⟨c, ec, h⟩ := bindR (agW.k_lg_has.eq_1 ..) h
    rw [agW.k_lg_has.eq_2] at h
    have hc := hasW_ok hN n _ _ _ _ _ hg hx ec
    by_cases c0 : c = 0
    · subst c0
      simp only [ne_eq, not_true_eq_false, ↓reduceIte] at h
      have : G.contains X = false := by revert hc; cases G.contains X <;> simp [b2w]
      obtain ⟨he, hr⟩ := cell_mk h
      exact ⟨he, by simp only [addGuardA, this]; exact .cons hr hx (hg.mono he)⟩
    · simp only [ne_eq, c0, not_false_eq_true, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have : G.contains X = true := by revert hc c0; cases G.contains X <;> simp [b2w]
      exact ⟨HeapExt.refl _, by simp only [addGuardA, this, ↓reduceIte]; exact hg⟩

/-- **`lg_union` is `gUnionA`.** -/
@[refines ConLeche.Level.guardUnion]
theorem unionGW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {acc g r : Word}
    {A G : List Name}, GdR N m acc A → GdR N m g G → unionGW n m acc g = some (r, m') →
    HeapExt m m' ∧ GdR N m' r (gUnionA A G) := by
  induction n with
  | zero => intro m m' acc g r A G _ _ h; simp [unionGW] at h
  | succ n ih =>
    intro m m' acc g r A G ha hg h
    rw [unionGW.eq_2] at h
    cases hg with
    | nil =>
      simp at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨HeapExt.refl _, by simpa [gUnionA] using ha⟩
    | @cons _ x nx c X G hc hx hG =>
      obtain ⟨f1, f2, -⟩ := hc.fields
      simp only [hc.1, ↓reduceIte, f1, f2] at h
      obtain ⟨z, ez, h⟩ := bindR (unionGW.k_lg_has.eq_1 ..) h
      rw [unionGW.k_lg_has.eq_2] at h
      have hz := hasW_ok hN n _ _ _ _ _ ha hx ez
      have e : gUnionA A (X :: G) = gUnionA (if A.contains X then A else X :: A) G := rfl
      rw [e]
      by_cases z0 : z = 0
      · subst z0
        have hb : A.contains X = false := by revert hz; cases A.contains X <;> simp [b2w]
        simp only [↓reduceIte] at h
        obtain ⟨a1, m₁, e₁, h⟩ := bindK (unionGW.k_lh_mk.eq_1 ..) h
        rw [unionGW.k_lh_mk.eq_2, unionGW.j1.eq_1] at h
        obtain ⟨he₁, hr⟩ := cell_mk e₁
        obtain ⟨he₂, hr2⟩ := ih (.cons hr hx (ha.mono he₁)) (hG.mono he₁) h
        exact ⟨he₁.trans he₂, by simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact hr2⟩
      · simp only [z0, ↓reduceIte, unionGW.j1.eq_1] at h
        have hb : A.contains X = true := by revert hz z0; cases A.contains X <;> simp [b2w]
        obtain ⟨he, hr⟩ := ih ha hG h
        exact ⟨he, by simp only [hb, ↓reduceIte]; exact hr⟩

/-- **`lg_erase` is `eraseA`.** -/
@[refines_part ConLeche.Level.extKey "erase"]
theorem eraseW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {g y r : Word} {G : List Name}
    {Y : Name}, GdR N m g G → N y Y → eraseW n m g y = some (r, m') →
    HeapExt m m' ∧ GdR N m' r (eraseA G Y) := by
  induction n with
  | zero => intro m m' g y r G Y _ _ h; simp [eraseW] at h
  | succ n ih =>
    intro m m' g y r G Y hg hy h
    rw [eraseW.eq_2] at h
    cases hg with
    | nil =>
      simp at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨HeapExt.refl _, by simpa [eraseA] using (GdR.nil : GdR N m 0 [])⟩
    | @cons _ x nx c X G hc hx hG =>
      obtain ⟨f1, f2, -⟩ := hc.fields
      simp only [hc.1, ↓reduceIte, f1, f2] at h
      obtain ⟨r₁, m₁, e₁, h⟩ := bindK (eraseW.k_lg_erase.eq_1 ..) h
      rw [eraseW.k_lg_erase.eq_2] at h
      obtain ⟨he₁, hr₁⟩ := ih hG hy e₁
      by_cases exy : x = y
      · simp only [exy, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have : X = Y := (name_beq hN hx hy).1 exy
        refine ⟨he₁, ?_⟩
        have e : eraseA (X :: G) Y = eraseA G Y := by simp [eraseA, this]
        rw [e]; exact hr₁
      · simp only [exy, ↓reduceIte] at h
        obtain ⟨he₂, hr⟩ := cell_mk h
        have : X ≠ Y := fun e => exy ((name_beq hN hx hy).2 e)
        refine ⟨he₁.trans he₂, ?_⟩
        have e : eraseA (X :: G) Y = X :: eraseA G Y := by simp [eraseA, this]
        rw [e]; exact .cons hr hx (hr₁.mono he₂)

/-! ## Normal forms -/

/-- **`nf_key_is` decides `KeyEq`.** -/
@[refines_part ConLeche.Level.NF.insertMax "the key"]
theorem keyIsW_ok (hN : NameRel N) (n : Nat) {u t x g z : Word} {T : Key × Nat} {key : Key}
    (hu : HdR N m u T) (hk : KeyR N m t x g key) (h : keyIsW n m u t x g = some z) :
    z = b2w (keyEqB T.1 key) := by
  obtain ⟨q, gu, nx, cu, hp⟩ := hu
  cases n with
  | zero => simp [keyIsW] at h
  | succ n =>
    rw [keyIsW.eq_2] at h
    obtain ⟨u1, u2, -⟩ := cu.fields
    cases hp with
    | @mk t' x' k' key' cq hk' hb =>
      obtain ⟨q1, q2, -⟩ := cq.fields
      simp only [u1, u2, q1, q2] at h
      cases hk' with
      | @const _ G' hg' =>
        cases hk with
        | @const _ G hg =>
          simp at h; rw [geqW_ok hN n hg' hg h]; simp [keyEqB]
        | @var _ _ X G hx hg =>
          simp at h; subst h; simp [keyEqB, b2w]
      | @var _ _ X' G' hx' hg' =>
        cases hk with
        | @const _ G hg =>
          simp at h; subst h; simp [keyEqB, b2w]
        | @var _ _ X G hx hg =>
          by_cases ex : x' = x
          · subst ex
            have := hN.fn _ _ _ hx' hx; subst this
            simp at h; rw [geqW_ok hN n hg' hg h]; simp [keyEqB]
          · simp [ex] at h; subst h
            have : X' ≠ X := fun e => ex ((name_beq hN hx' hx).2 e)
            simp [keyEqB, this, b2w]

/-- **`nf_ins` is `insA`.** -/
@[refines ConLeche.Level.NF.insertMax]
theorem insW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {p t x g k r : Word}
    {L : List (Key × Nat)} {key : Key}, NfR N m p L → KeyR N m t x g key → k.toNat ≤ 2 ^ 62 →
    insW n m p t x g k = some (r, m') → HeapExt m m' ∧ NfR N m' r (insA L key k.toNat) := by
  induction n with
  | zero => intro m m' p t x g k r L key _ _ _ h; simp [insW] at h
  | succ n ih =>
    intro m m' p t x g k r L key hp hk hkb h
    rw [insW.eq_2] at h
    cases hp with
    | nil =>
      simp only [↓reduceIte] at h
      obtain ⟨q, m₁, e₁, h⟩ := bindK (insW.k_lh_mk.eq_1 ..) h
      rw [insW.k_lh_mk.eq_2] at h
      obtain ⟨he₁, hq⟩ := cell_mk e₁
      obtain ⟨he₂, hr⟩ := cell_mk h
      exact ⟨he₁.trans he₂, by
        simp only [insA]
        exact .cons hr ((PcR.mk hq (hk.mono he₁) hkb).mono he₂) .nil⟩
    | @cons _ q pg nx T L cp hT hL =>
      obtain ⟨f1, f2, f3⟩ := cp.fields
      simp only [cp.1, ↓reduceIte, f1, f2, f3] at h
      obtain ⟨c, ec, h⟩ := bindR (insW.k_nf_key_is.eq_1 ..) h
      rw [insW.k_nf_key_is.eq_2] at h
      have hc := keyIsW_ok hN n ⟨_, _, _, cp, hT⟩ hk ec
      cases hT with
      | @mk tq xq kq keyT cq hkT hbT =>
        obtain ⟨g1, g2, g3⟩ := cq.fields
        simp only [g1, g2, g3] at h
        simp only at hc
        by_cases c0 : c = 0
        · simp only [c0, ne_eq, not_true_eq_false, ↓reduceIte] at h
          have hb : keyEqB keyT key = false := by
            subst c0; revert hc; cases keyEqB keyT key <;> simp [b2w]
          obtain ⟨r₁, m₁, e₁, h⟩ := bindK (insW.k_nf_ins.eq_1 ..) h
          rw [insW.k_nf_ins.eq_2] at h
          obtain ⟨he₁, hr₁⟩ := ih hL hk hkb e₁
          obtain ⟨he₂, hr⟩ := cell_mk h
          refine ⟨he₁.trans he₂, ?_⟩
          simp only [insA, hb, Bool.false_eq_true, ↓reduceIte]
          exact .cons hr (((PcR.mk cq hkT hbT).mono he₁).mono he₂) (hr₁.mono he₂)
        · simp only [c0, ne_eq, not_false_eq_true, ↓reduceIte] at h
          have hb : keyEqB keyT key = true := by
            revert hc c0; cases keyEqB keyT key <;> simp [b2w]
          by_cases hle : k ≤ kq
          · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨HeapExt.refl _, ?_⟩
            have : k.toNat ≤ kq.toNat := UInt64.le_iff_toNat_le.mp hle
            simp only [insA, hb, this, ↓reduceIte]
            exact .cons cp (.mk cq hkT hbT) hL
          · simp only [hle, ↓reduceIte] at h
            obtain ⟨q', m₁, e₁, h⟩ := bindK (insW.k_lh_mk_2.eq_1 ..) h
            rw [insW.k_lh_mk_2.eq_2] at h
            obtain ⟨he₁, hq'⟩ := cell_mk e₁
            obtain ⟨he₂, hr⟩ := cell_mk h
            have : ¬ k.toNat ≤ kq.toNat := fun e => hle (UInt64.le_iff_toNat_le.mpr e)
            refine ⟨he₁.trans he₂, ?_⟩
            simp only [insA, hb, this, ↓reduceIte]
            exact .cons hr ((PcR.mk hq' (hkT.mono he₁) hkb).mono he₂) ((hL.mono he₁).mono he₂)

/-- **`nf_union` is `unionA`.** -/
@[refines ConLeche.Level.NF.union]
theorem unionW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {a b r : Word}
    {A B : List (Key × Nat)}, NfR N m a A → NfR N m b B → unionW n m a b = some (r, m') →
    HeapExt m m' ∧ NfR N m' r (unionA A B) := by
  induction n with
  | zero => intro m m' a b r A B _ _ h; simp [unionW] at h
  | succ n ih =>
    intro m m' a b r A B ha hb h
    rw [unionW.eq_2] at h
    cases hb with
    | nil =>
      simp at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨HeapExt.refl _, by simpa [unionA] using ha⟩
    | @cons _ q pg nx T B cp hT hB =>
      obtain ⟨f1, f2, f3⟩ := cp.fields
      cases hT with
      | @mk tq xq kq keyT cq hkT hbT =>
        obtain ⟨g1, g2, g3⟩ := cq.fields
        simp only [cp.1, ↓reduceIte, f1, f2, f3, g1, g2, g3] at h
        obtain ⟨a₁, m₁, e₁, h⟩ := bindK (unionW.k_nf_ins.eq_1 ..) h
        rw [unionW.k_nf_ins.eq_2] at h
        obtain ⟨he₁, ha₁⟩ := insW_ok hN n ha hkT hbT e₁
        obtain ⟨he₂, hr⟩ := ih ha₁ (hB.mono he₁) h
        exact ⟨he₁.trans he₂, by simpa [unionA] using hr⟩

/-- **`nf_add1` is `add1A`.** -/
@[refines_part ConLeche.Level.NF.shift "map"]
theorem add1W_ok (n : Nat) : ∀ {m m' : Mem} {p r : Word} {L : List (Key × Nat)},
    NfR N m p L → add1W n m p = some (r, m') → HeapExt m m' ∧ NfR N m' r (add1A L) := by
  induction n with
  | zero => intro m m' p r L _ h; simp [add1W] at h
  | succ n ih =>
    intro m m' p r L hp h
    rw [add1W.eq_2] at h
    cases hp with
    | nil =>
      simp at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨HeapExt.refl _, by simpa [add1A] using (NfR.nil : NfR N m 0 [])⟩
    | @cons _ q pg nx T L cp hT hL =>
      obtain ⟨f1, f2, f3⟩ := cp.fields
      cases hT with
      | @mk tq xq kq keyT cq hkT hbT =>
        obtain ⟨g1, g2, g3⟩ := cq.fields
        simp only [cp.1, ↓reduceIte, f1, f2, f3, g1, g2, g3] at h
        by_cases h62 : kq >>> 62 = 0
        · simp only [h62, ne_eq, not_true_eq_false, ↓reduceIte] at h
          obtain ⟨e1, hk1⟩ := succ_off h62
          obtain ⟨r₁, m₁, e₁, h⟩ := bindK (add1W.k_nf_add1.eq_1 ..) h
          rw [add1W.k_nf_add1.eq_2] at h
          obtain ⟨q', m₂, e₂, h⟩ := bindK (add1W.k_lh_mk.eq_1 ..) h
          rw [add1W.k_lh_mk.eq_2] at h
          obtain ⟨he₁, hr₁⟩ := ih hL e₁
          obtain ⟨he₂, hq'⟩ := cell_mk e₂
          obtain ⟨he₃, hr⟩ := cell_mk h
          refine ⟨(he₁.trans he₂).trans he₃, ?_⟩
          have : add1A ((keyT, kq.toNat) :: L) = (keyT, (kq + 1).toNat) :: add1A L := by
            simp [add1A, e1]
          rw [this]
          exact .cons hr ((PcR.mk hq' ((hkT.mono he₁).mono he₂) hk1).mono he₃)
            ((hr₁.mono he₂).mono he₃)
        · simp [h62] at h

/-- **`nf_succ` is `succA`.** -/
@[refines ConLeche.Level.NF.shift]
theorem succW_ok (hN : NameRel N) (n : Nat) {p r : Word} {L : List (Key × Nat)}
    (hp : NfR N m p L) (h : succW n m p = some (r, m')) :
    HeapExt m m' ∧ NfR N m' r (succA L) := by
  cases n with
  | zero => simp [succW] at h
  | succ n =>
    rw [succW.eq_2] at h
    obtain ⟨r₁, m₁, e₁, h⟩ := bindK (succW.k_nf_add1.eq_1 ..) h
    rw [succW.k_nf_add1.eq_2] at h
    obtain ⟨he₁, hr₁⟩ := add1W_ok n hp e₁
    obtain ⟨he₂, hr⟩ := insW_ok hN n hr₁ (.const .nil) (by decide) h
    exact ⟨he₁.trans he₂, by simpa [succA] using hr⟩

/-- **`nf_extend` is `extendA`.** -/
@[refines ConLeche.Level.NF.extend]
theorem extendW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {c u acc r : Word}
    {C : List Name} {U A : List (Key × Nat)}, GdR N m c C → NfR N m u U → NfR N m acc A →
    extendW n m c u acc = some (r, m') → HeapExt m m' ∧ NfR N m' r (extendA C U A) := by
  induction n with
  | zero => intro m m' c u acc r C U A _ _ _ h; simp [extendW] at h
  | succ n ih =>
    intro m m' c u acc r C U A hc hu ha h
    rw [extendW.eq_2] at h
    cases hu with
    | nil =>
      simp at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨HeapExt.refl _, by simpa [extendA] using ha⟩
    | @cons _ q pg nx T U cp hT hU =>
      obtain ⟨f1, f2, f3⟩ := cp.fields
      cases hT with
      | @mk tq xq kq keyT cq hkT hbT =>
        obtain ⟨g1, g2, g3⟩ := cq.fields
        simp only [cp.1, ↓reduceIte, f1, f2, f3, g1, g2, g3] at h
        obtain ⟨g₁, m₁, e₁, h⟩ := bindK (extendW.k_lg_union.eq_1 ..) h
        rw [extendW.k_lg_union.eq_2] at h
        cases hkT with
        | @const _ G hG =>
          obtain ⟨he₁, hg₁⟩ := unionGW_ok hN n hc hG e₁
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, extendW.j1.eq_1] at h
          obtain ⟨a₂, m₂, e₂, h⟩ := bindK (extendW.k_nf_ins.eq_1 ..) h
          rw [extendW.k_nf_ins.eq_2] at h
          obtain ⟨he₂, ha₂⟩ := insW_ok hN n (ha.mono he₁) (.const hg₁) hbT e₂
          obtain ⟨he₃, hr⟩ := ih ((hc.mono he₁).mono he₂) ((hU.mono he₁).mono he₂) ha₂ h
          exact ⟨(he₁.trans he₂).trans he₃, by simpa [extendA, extKeyA] using hr⟩
        | @var _ _ X G hx hG =>
          obtain ⟨he₁, hg₁⟩ := unionGW_ok hN n hc hG e₁
          simp only [ne_eq, show ¬((1 : Word) = 0) from by decide, not_false_eq_true,
            ↓reduceIte] at h
          obtain ⟨g₂, m₂, e₂, h⟩ := bindK (extendW.k_lg_erase.eq_1 ..) h
          rw [extendW.k_lg_erase.eq_2, extendW.j1.eq_1] at h
          obtain ⟨he₂, hg₂⟩ := eraseW_ok hN n hg₁ hx e₂
          obtain ⟨a₃, m₃, e₃, h⟩ := bindK (extendW.k_nf_ins.eq_1 ..) h
          rw [extendW.k_nf_ins.eq_2] at h
          obtain ⟨he₃, ha₃⟩ := insW_ok hN n ((ha.mono he₁).mono he₂) (.var hx hg₂) hbT e₃
          obtain ⟨he₄, hr⟩ := ih (((hc.mono he₁).mono he₂).mono he₃)
            (((hU.mono he₁).mono he₂).mono he₃) ha₃ h
          exact ⟨((he₁.trans he₂).trans he₃).trans he₄, by simpa [extendA, extKeyA] using hr⟩

/-! ## Conditions -/

/-- **`cd_any_in` is `addCond`'s test.** -/
@[refines_part ConLeche.Level.addCond "any"]
theorem anyInW_ok (hN : NameRel N) (n : Nat) : ∀ {cs c z : Word} {CS : List (List Name)}
    {C : List Name}, CdR N m cs CS → GdR N m c C → anyInW n m cs c = some z →
    z = b2w (CS.any fun d => subsetNames d C) := by
  induction n with
  | zero => intro cs c z CS C _ _ h; simp [anyInW] at h
  | succ n ih =>
    intro cs c z CS C hcs hc h
    rw [anyInW.eq_2] at h
    cases hcs with
    | nil => simp at h; subst h; rfl
    | @cons _ d nx G CS cd hG hCS =>
      obtain ⟨f1, f2, -⟩ := cd.fields
      simp only [cd.1, ↓reduceIte, f1, f2] at h
      obtain ⟨y, ey, h⟩ := bindR (anyInW.k_lg_sub.eq_1 ..) h
      rw [anyInW.k_lg_sub.eq_2] at h
      have hy := subW_ok hN n _ _ _ _ _ hG hc ey
      by_cases y0 : y = 0
      · simp only [y0, ne_eq, not_true_eq_false, ↓reduceIte] at h
        rw [ih hCS hc h]
        have : subsetNames G C = false := by
          subst y0; revert hy; cases subsetNames G C <;> simp [b2w]
        simp [this]
      · simp only [ne_eq, y0, not_false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
        have : subsetNames G C = true := by revert hy y0; cases subsetNames G C <;> simp [b2w]
        simp [this, b2w]

/-- **`cd_without` is `addCond`'s filter.** -/
@[refines_part ConLeche.Level.addCond "filter"]
theorem withoutW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {cs c r : Word}
    {CS : List (List Name)} {C : List Name}, CdR N m cs CS → GdR N m c C →
    withoutW n m cs c = some (r, m') →
    HeapExt m m' ∧ CdR N m' r (CS.filter fun d => !subsetNames C d) := by
  induction n with
  | zero => intro m m' cs c r CS C _ _ h; simp [withoutW] at h
  | succ n ih =>
    intro m m' cs c r CS C hcs hc h
    rw [withoutW.eq_2] at h
    cases hcs with
    | nil => simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨HeapExt.refl _, .nil⟩
    | @cons _ d nx G CS cd hG hCS =>
      obtain ⟨f1, f2, -⟩ := cd.fields
      simp only [cd.1, ↓reduceIte, f1, f2] at h
      obtain ⟨r₁, m₁, e₁, h⟩ := bindK (withoutW.k_cd_without.eq_1 ..) h
      rw [withoutW.k_cd_without.eq_2] at h
      obtain ⟨he₁, hr₁⟩ := ih hCS hc e₁
      obtain ⟨y, ey, h⟩ := bindR (withoutW.k_lg_sub.eq_1 ..) h
      rw [withoutW.k_lg_sub.eq_2] at h
      have hy := subW_ok hN n _ _ _ _ _ (hc.mono he₁) (hG.mono he₁) ey
      by_cases y0 : y = 0
      · simp only [y0, ne_eq, not_true_eq_false, ↓reduceIte] at h
        have : subsetNames C G = false := by
          subst y0; revert hy; cases subsetNames C G <;> simp [b2w]
        obtain ⟨he₂, hr⟩ := cell_mk h
        refine ⟨he₁.trans he₂, ?_⟩
        simp only [List.filter_cons, this, Bool.not_false, ↓reduceIte]
        exact .cons hr ((hG.mono he₁).mono he₂) (hr₁.mono he₂)
      · simp only [ne_eq, y0, not_false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have : subsetNames C G = true := by revert hy y0; cases subsetNames C G <;> simp [b2w]
        exact ⟨he₁, by simpa [List.filter_cons, this] using hr₁⟩

/-- **`cd_add` is `addCond`.** -/
@[refines ConLeche.Level.addCond]
theorem cdAddW_ok (hN : NameRel N) (n : Nat) {c cs r : Word} {C : List Name}
    {CS : List (List Name)} (hc : GdR N m c C) (hcs : CdR N m cs CS)
    (h : cdAddW n m c cs = some (r, m')) : HeapExt m m' ∧ CdR N m' r (addCond C CS) := by
  cases n with
  | zero => simp [cdAddW] at h
  | succ n =>
    rw [cdAddW.eq_2] at h
    obtain ⟨y, ey, h⟩ := bindR (cdAddW.k_cd_any_in.eq_1 ..) h
    rw [cdAddW.k_cd_any_in.eq_2] at h
    have hy := anyInW_ok hN n hcs hc ey
    by_cases y0 : y = 0
    · simp only [y0, ne_eq, not_true_eq_false, ↓reduceIte] at h
      obtain ⟨r₁, m₁, e₁, h⟩ := bindK (cdAddW.k_cd_without.eq_1 ..) h
      rw [cdAddW.k_cd_without.eq_2] at h
      obtain ⟨he₁, hr₁⟩ := withoutW_ok hN n hcs hc e₁
      obtain ⟨he₂, hr⟩ := cell_mk h
      have : (CS.any fun d => subsetNames d C) = false := by
        subst y0; revert hy; cases (CS.any fun d => subsetNames d C) <;> simp [b2w]
      refine ⟨he₁.trans he₂, ?_⟩
      simp only [addCond, this, Bool.false_eq_true, ↓reduceIte]
      exact .cons hr ((hc.mono he₁).mono he₂) (hr₁.mono he₂)
    · simp only [ne_eq, y0, not_false_eq_true, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have : (CS.any fun d => subsetNames d C) = true := by
        revert hy y0; cases (CS.any fun d => subsetNames d C) <;> simp [b2w]
      exact ⟨HeapExt.refl _, by simp only [addCond, this, ↓reduceIte]; exact hcs⟩

/-- **`nf_conds` is `condsA`.** -/
@[refines ConLeche.Level.NF.conds]
theorem condsW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {v cs r : Word}
    {V : List (Key × Nat)} {CS : List (List Name)}, NfR N m v V → CdR N m cs CS →
    condsW n m v cs = some (r, m') → HeapExt m m' ∧ CdR N m' r (condsA V CS) := by
  induction n with
  | zero => intro m m' v cs r V CS _ _ h; simp [condsW] at h
  | succ n ih =>
    intro m m' v cs r V CS hv hcs h
    rw [condsW.eq_2] at h
    cases hv with
    | nil =>
      simp at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨HeapExt.refl _, by simpa [condsA] using hcs⟩
    | @cons _ q pg nx T V cp hT hV =>
      obtain ⟨f1, f2, f3⟩ := cp.fields
      cases hT with
      | @mk tq xq kq keyT cq hkT hbT =>
        obtain ⟨g1, g2, g3⟩ := cq.fields
        simp only [cp.1, ↓reduceIte, f1, f2, f3, g1, g2, g3] at h
        cases hkT with
        | @const _ G hG =>
          simp only [↓reduceIte] at h
          by_cases k0 : kq = 0
          · subst k0
            simp only [ne_eq, not_true_eq_false, ↓reduceIte, condsW.j1.eq_1] at h
            obtain ⟨he, hr⟩ := ih hV hcs h
            exact ⟨he, by simpa [condsA, condA] using hr⟩
          · simp only [ne_eq, k0, not_false_eq_true, ↓reduceIte] at h
            obtain ⟨c₁, m₁, e₁, h⟩ := bindK (condsW.k_cd_add.eq_1 ..) h
            rw [condsW.k_cd_add.eq_2, condsW.j1.eq_1] at h
            obtain ⟨he₁, hc₁⟩ := cdAddW_ok hN n hG hcs e₁
            obtain ⟨he₂, hr⟩ := ih (hV.mono he₁) hc₁ h
            have : kq.toNat ≠ 0 := fun e => k0 (UInt64.toNat_inj.mp (by simpa using e))
            exact ⟨he₁.trans he₂, by simpa [condsA, condA, this] using hr⟩
        | @var _ _ X G hx hG =>
          simp only [show ¬((1 : Word) = 0) from by decide, ↓reduceIte] at h
          obtain ⟨c₁, m₁, e₁, h⟩ := bindK (condsW.k_lg_add_guard.eq_1 ..) h
          rw [condsW.k_lg_add_guard.eq_2] at h
          obtain ⟨he₁, hc₁⟩ := agW_ok hN n hx hG e₁
          obtain ⟨c₂, m₂, e₂, h⟩ := bindK (condsW.k_cd_add.eq_1 ..) h
          rw [condsW.k_cd_add.eq_2, condsW.j1.eq_1] at h
          obtain ⟨he₂, hc₂⟩ := cdAddW_ok hN n hc₁ (hcs.mono he₁) e₂
          obtain ⟨he₃, hr⟩ := ih ((hV.mono he₁).mono he₂) hc₂ h
          exact ⟨(he₁.trans he₂).trans he₃, by simpa [condsA, condA] using hr⟩

/-- **`nf_imax_go` is `imaxA`'s fold.** -/
@[refines_part ConLeche.Level.NF.imax "foldl"]
theorem imaxGoW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {u cs acc r : Word}
    {U A : List (Key × Nat)} {CS : List (List Name)}, NfR N m u U → CdR N m cs CS →
    NfR N m acc A → imaxGoW n m u cs acc = some (r, m') →
    HeapExt m m' ∧ NfR N m' r (CS.foldl (fun acc c => extendA c U acc) A) := by
  induction n with
  | zero => intro m m' u cs acc r U A CS _ _ _ h; simp [imaxGoW] at h
  | succ n ih =>
    intro m m' u cs acc r U A CS hu hcs ha h
    rw [imaxGoW.eq_2] at h
    cases hcs with
    | nil => simp at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨HeapExt.refl _, by simpa using ha⟩
    | @cons _ d nx G CS cd hG hCS =>
      obtain ⟨f1, f2, -⟩ := cd.fields
      simp only [cd.1, ↓reduceIte, f1, f2] at h
      obtain ⟨a₁, m₁, e₁, h⟩ := bindK (imaxGoW.k_nf_extend.eq_1 ..) h
      rw [imaxGoW.k_nf_extend.eq_2] at h
      obtain ⟨he₁, ha₁⟩ := extendW_ok hN n hG hu ha e₁
      obtain ⟨he₂, hr⟩ := ih (hu.mono he₁) (hCS.mono he₁) ha₁ h
      exact ⟨he₁.trans he₂, by simpa using hr⟩

/-- **`nf_imax` is `imaxA`.** -/
@[refines ConLeche.Level.NF.imax]
theorem imaxW_ok (hN : NameRel N) (n : Nat) {u v r : Word} {U V : List (Key × Nat)}
    (hu : NfR N m u U) (hv : NfR N m v V) (h : imaxW n m u v = some (r, m')) :
    HeapExt m m' ∧ NfR N m' r (imaxA U V) := by
  cases n with
  | zero => simp [imaxW] at h
  | succ n =>
    rw [imaxW.eq_2] at h
    obtain ⟨c₁, m₁, e₁, h⟩ := bindK (imaxW.k_nf_conds.eq_1 ..) h
    rw [imaxW.k_nf_conds.eq_2] at h
    obtain ⟨he₁, hc₁⟩ := condsW_ok hN n hv .nil e₁
    obtain ⟨he₂, hr⟩ := imaxGoW_ok hN n (hu.mono he₁) hc₁ (hv.mono he₁) h
    exact ⟨he₁.trans he₂, by simpa [imaxA] using hr⟩

/-! ## Domination -/

/-- **`pc_le` is `pieceLe`.** -/
@[refines ConLeche.Level.pieceLe]
theorem pleW_ok (hN : NameRel N) (n : Nat) {t u z : Word} {T U : Key × Nat} (ht : HdR N m t T)
    (hu : HdR N m u U) (h : pleW n m t u = some z) : z = b2w (pieceLe T.1 T.2 U.1 U.2) := by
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
    | @mk tq xq kt keyT cq hkT hkt =>
      obtain ⟨q1, q2, q3⟩ := cq.fields
      cases hu with
      | @mk tr xr ku keyU cr hkU hku =>
        obtain ⟨r1, r2, r3⟩ := cr.fields
        simp only [q1, q2, q3, r1, r2, r3] at h
        cases hkT with
        | @const _ G hG =>
          cases hkU with
          | @const _ H hH =>
            simp only [↓reduceIte, off_lt] at h
            by_cases c : ku.toNat < kt.toNat
            · simp only [c, ↓reduceIte, Option.some.injEq] at h; subst h
              simp [pieceLe, Nat.not_le.mpr c, b2w]
            · simp only [c, ↓reduceIte] at h
              rw [subW_ok hN n _ _ _ _ _ hH hG h]
              simp [pieceLe, Nat.not_lt.mp c]
          | @var _ _ Y H hy hH =>
            simp only [↓reduceIte, off_succ_lt hku] at h
            simp at h
            by_cases c : ku.toNat + 1 < kt.toNat
            · simp only [c, ↓reduceIte, Option.some.injEq] at h; subst h
              simp [pieceLe, b2w]; omega
            · simp only [c, ↓reduceIte] at h
              obtain ⟨c', e₁, h⟩ := bindR (pleW.k_lg_has.eq_1 ..) h
              rw [pleW.k_lg_has.eq_2] at h
              have hc := hasW_ok hN n _ _ _ _ _ hG hy e₁
              have hle : kt.toNat ≤ ku.toNat + 1 := by omega
              by_cases c0 : c' = 0
              · simp only [c0, ↓reduceIte, Option.some.injEq] at h; subst h; subst c0
                have : G.contains Y = false := by revert hc; cases G.contains Y <;> simp [b2w]
                have hm : Y ∉ G := by simpa using this
                simp [pieceLe, hm, b2w]
              · simp only [c0, ↓reduceIte] at h
                have : G.contains Y = true := by revert hc c0; cases G.contains Y <;> simp [b2w]
                have hm : Y ∈ G := by simpa using this
                rw [subW_ok hN n _ _ _ _ _ hH hG h]
                simp [pieceLe, hm, hle]
        | @var _ _ X G hx hG =>
          cases hkU with
          | @const _ H hH =>
            simp at h; subst h; rfl
          | @var _ _ Y H hy hH =>
            simp only [off_lt] at h
            simp at h
            by_cases c : xq ≠ xr ∨ ku.toNat < kt.toNat
            · simp only [c, ↓reduceIte, Option.some.injEq] at h; subst h
              rcases c with c | c
              · have : X ≠ Y := fun e => c ((name_beq hN hx hy).2 e)
                simp [pieceLe, this, b2w]
              · simp [pieceLe, Nat.not_le.mpr c, b2w]
            · simp only [c, ↓reduceIte] at h
              simp only [ne_eq, not_or, Decidable.not_not, Nat.not_lt] at c
              have hXY := (name_beq hN hx hy).1 c.1
              rw [subcW_ok hN n _ _ _ _ _ _ _ hH hx hG h]
              simp [pieceLe, hXY, c.2]

/-- **`pc_any` is `any (pieceLe t)`.** -/
@[refines_part ConLeche.Level.normLe "b.any (pieceLe t)"]
theorem panyW_ok (hN : NameRel N) (n : Nat) : ∀ (t b z : Word) (T : Key × Nat)
    (B : List (Key × Nat)), HdR N m t T → NfR N m b B → panyW n m t b = some z →
    z = b2w (B.any fun q => pieceLe T.1 T.2 q.1 q.2) := by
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
        have : pieceLe T.1 T.2 U.1 U.2 = false := by
          subst c0; revert hc; cases pieceLe T.1 T.2 U.1 U.2 <;> simp [b2w]
        simp [this]
      · simp only [ne_eq, c0, not_false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h
        have : pieceLe T.1 T.2 U.1 U.2 = true := by
          revert hc c0; cases pieceLe T.1 T.2 U.1 U.2 <;> simp [b2w]
        simp [this, b2w]

/-- **`pc_all` is `listLe`.** -/
@[refines ConLeche.Level.normLe]
theorem pallW_ok (hN : NameRel N) (n : Nat) : ∀ (a b z : Word) (A B : List (Key × Nat)),
    NfR N m a A → NfR N m b B → pallW n m a b = some z → z = b2w (listLe A B) := by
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
        have : (B.any fun q => pieceLe T.1 T.2 q.1 q.2) = false := by
          subst c0; revert hc; cases (B.any fun q => pieceLe T.1 T.2 q.1 q.2) <;> simp [b2w]
        simp only [listLe, List.all_cons, this, Bool.false_and]; rfl
      · simp only [c0, ↓reduceIte] at h
        rw [(ca.fields).2.2] at h
        rw [ih _ _ _ _ _ hA hb h]
        have : (B.any fun q => pieceLe T.1 T.2 q.1 q.2) = true := by
          revert hc c0; cases (B.any fun q => pieceLe T.1 T.2 q.1 q.2) <;> simp [b2w]
        simp only [listLe, List.all_cons, this, Bool.true_and]

end L.Arena
