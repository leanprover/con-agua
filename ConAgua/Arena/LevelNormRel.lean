module

public import ConAgua.Arena.LevelNorm
public import ConAgua.Arena.LevelCellRel
public import ConAgua.Arena.LevelNFSpec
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
  sorry

/-- **`lg_add_guard` is `addGuardA`.** -/
@[refines_part ConLeche.Level.condOf "guardUnion [x] g"]
theorem agW_ok (hN : NameRel N) (n : Nat) {x g r : Word} {X : Name} {G : List Name}
    (hx : N x X) (hg : GdR N m g G) (h : agW n m x g = some (r, m')) :
    HeapExt m m' ∧ GdR N m' r (addGuardA X G) := by
  sorry

/-- **`lg_union` is `gUnionA`.** -/
@[refines ConLeche.Level.guardUnion]
theorem unionGW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {acc g r : Word}
    {A G : List Name}, GdR N m acc A → GdR N m g G → unionGW n m acc g = some (r, m') →
    HeapExt m m' ∧ GdR N m' r (gUnionA A G) := by
  sorry

/-- **`lg_erase` is `eraseA`.** -/
@[refines_part ConLeche.Level.extKey "erase"]
theorem eraseW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {g y r : Word} {G : List Name}
    {Y : Name}, GdR N m g G → N y Y → eraseW n m g y = some (r, m') →
    HeapExt m m' ∧ GdR N m' r (eraseA G Y) := by
  sorry

/-! ## Normal forms -/

/-- **`nf_key_is` decides `KeyEq`.** -/
@[refines_part ConLeche.Level.NF.insertMax "the key"]
theorem keyIsW_ok (hN : NameRel N) (n : Nat) {u t x g z : Word} {T : Key × Nat} {key : Key}
    (hu : HdR N m u T) (hk : KeyR N m t x g key) (h : keyIsW n m u t x g = some z) :
    z = b2w (keyEqB T.1 key) := by
  sorry

/-- **`nf_ins` is `insA`.** -/
@[refines ConLeche.Level.NF.insertMax]
theorem insW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {p t x g k r : Word}
    {L : List (Key × Nat)} {key : Key}, NfR N m p L → KeyR N m t x g key → k.toNat ≤ 2 ^ 62 →
    insW n m p t x g k = some (r, m') → HeapExt m m' ∧ NfR N m' r (insA L key k.toNat) := by
  sorry

/-- **`nf_union` is `unionA`.** -/
@[refines ConLeche.Level.NF.union]
theorem unionW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {a b r : Word}
    {A B : List (Key × Nat)}, NfR N m a A → NfR N m b B → unionW n m a b = some (r, m') →
    HeapExt m m' ∧ NfR N m' r (unionA A B) := by
  sorry

/-- **`nf_add1` is `add1A`.** -/
@[refines_part ConLeche.Level.NF.shift "map"]
theorem add1W_ok (n : Nat) : ∀ {m m' : Mem} {p r : Word} {L : List (Key × Nat)},
    NfR N m p L → add1W n m p = some (r, m') → HeapExt m m' ∧ NfR N m' r (add1A L) := by
  sorry

/-- **`nf_succ` is `succA`.** -/
@[refines ConLeche.Level.NF.shift]
theorem succW_ok (hN : NameRel N) (n : Nat) {p r : Word} {L : List (Key × Nat)}
    (hp : NfR N m p L) (h : succW n m p = some (r, m')) :
    HeapExt m m' ∧ NfR N m' r (succA L) := by
  sorry

/-- **`nf_extend` is `extendA`.** -/
@[refines ConLeche.Level.NF.extend]
theorem extendW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {c u acc r : Word}
    {C : List Name} {U A : List (Key × Nat)}, GdR N m c C → NfR N m u U → NfR N m acc A →
    extendW n m c u acc = some (r, m') → HeapExt m m' ∧ NfR N m' r (extendA C U A) := by
  sorry

/-! ## Conditions -/

/-- **`cd_any_in` is `addCond`'s test.** -/
@[refines_part ConLeche.Level.addCond "any"]
theorem anyInW_ok (hN : NameRel N) (n : Nat) : ∀ {cs c z : Word} {CS : List (List Name)}
    {C : List Name}, CdR N m cs CS → GdR N m c C → anyInW n m cs c = some z →
    z = b2w (CS.any fun d => subsetNames d C) := by
  sorry

/-- **`cd_without` is `addCond`'s filter.** -/
@[refines_part ConLeche.Level.addCond "filter"]
theorem withoutW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {cs c r : Word}
    {CS : List (List Name)} {C : List Name}, CdR N m cs CS → GdR N m c C →
    withoutW n m cs c = some (r, m') →
    HeapExt m m' ∧ CdR N m' r (CS.filter fun d => !subsetNames C d) := by
  sorry

/-- **`cd_add` is `addCond`.** -/
@[refines ConLeche.Level.addCond]
theorem cdAddW_ok (hN : NameRel N) (n : Nat) {c cs r : Word} {C : List Name}
    {CS : List (List Name)} (hc : GdR N m c C) (hcs : CdR N m cs CS)
    (h : cdAddW n m c cs = some (r, m')) : HeapExt m m' ∧ CdR N m' r (addCond C CS) := by
  sorry

/-- **`nf_conds` is `condsA`.** -/
@[refines ConLeche.Level.NF.conds]
theorem condsW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {v cs r : Word}
    {V : List (Key × Nat)} {CS : List (List Name)}, NfR N m v V → CdR N m cs CS →
    condsW n m v cs = some (r, m') → HeapExt m m' ∧ CdR N m' r (condsA V CS) := by
  sorry

/-- **`nf_imax_go` is `imaxA`'s fold.** -/
@[refines_part ConLeche.Level.NF.imax "foldl"]
theorem imaxGoW_ok (hN : NameRel N) (n : Nat) : ∀ {m m' : Mem} {u cs acc r : Word}
    {U A : List (Key × Nat)} {CS : List (List Name)}, NfR N m u U → CdR N m cs CS →
    NfR N m acc A → imaxGoW n m u cs acc = some (r, m') →
    HeapExt m m' ∧ NfR N m' r (CS.foldl (fun acc c => extendA c U acc) A) := by
  sorry

/-- **`nf_imax` is `imaxA`.** -/
@[refines ConLeche.Level.NF.imax]
theorem imaxW_ok (hN : NameRel N) (n : Nat) {u v r : Word} {U V : List (Key × Nat)}
    (hu : NfR N m u U) (hv : NfR N m v V) (h : imaxW n m u v = some (r, m')) :
    HeapExt m m' ∧ NfR N m' r (imaxA U V) := by
  sorry

/-! ## Domination -/

/-- **`pc_le` is `pieceLe`.** -/
@[refines ConLeche.Level.pieceLe]
theorem pleW_ok (hN : NameRel N) (n : Nat) {t u z : Word} {T U : Key × Nat} (ht : HdR N m t T)
    (hu : HdR N m u U) (h : pleW n m t u = some z) : z = b2w (pieceLe T.1 T.2 U.1 U.2) := by
  sorry

/-- **`pc_any` is `any (pieceLe t)`.** -/
@[refines_part ConLeche.Level.normLe "b.any (pieceLe t)"]
theorem panyW_ok (hN : NameRel N) (n : Nat) : ∀ (t b z : Word) (T : Key × Nat)
    (B : List (Key × Nat)), HdR N m t T → NfR N m b B → panyW n m t b = some z →
    z = b2w (B.any fun q => pieceLe T.1 T.2 q.1 q.2) := by
  sorry

/-- **`pc_all` is `listLe`.** -/
@[refines ConLeche.Level.normLe]
theorem pallW_ok (hN : NameRel N) (n : Nat) : ∀ (a b z : Word) (A B : List (Key × Nat)),
    NfR N m a A → NfR N m b B → pallW n m a b = some z → z = b2w (listLe A B) := by
  sorry

end L.Arena
