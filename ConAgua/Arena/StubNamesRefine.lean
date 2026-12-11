module

import ConAgua.Arena.DeclNatSpec
import ConAgua.Arena.GrindAttr
import ConAgua.Arena.IndGrindAttr
import ConAgua.L.GrindAttr
import Std.WP.Tactic
import ConAgua.L.ModelGen
public import ConAgua.Arena.DeclRec
import Std.WP.Triple.SpecLemmas
public import ConAgua.Arena.DeclHeader
public import ConAgua.Arena.SimLib
import all ConAgua.Arena.StubNames
public import ConAgua.Arena.StubNames
public import ConAgua.Arena.IndStubs

@[expose] public section

/-!
# `reserved_rec_name` refines `reservedRecName`; `lit_guard_has` is `litGuardNames.contains`
(lane `tails`)

`StubNames.lean`'s L code (lane `stubs`), under the inductive stage's relation `StageR` in its
`RefAM` shape (as `natOpNames_refines`, `DeclNatSpec.lean`), so that lane `indproofs3` can
discharge `IndStubs.lean`'s `reservedRecName_spec` from it. Every function here only reads the
pin table: the memory is unchanged, and the twin's runs are pure reads of a filled table
(`PinsFull`, from the flag the first `pin_at` checks).

The models (`prhW`, `lghW`, `bohW`, `olgW`, `rrbW`, `rrnW`, `nonW`) are generated (`l_model`), each pin read
through `pin_at`'s model `pinAtW`.

* `pin_range_has(x, k, hi)`: its model `prhW`, and what a returned word says: `1` iff `x` is one of the pins `k ‥ hi - 1` (`prhW_iff`).
* `lit_guard_has(x)`: the fourteen literal-guard pins read, then the `||` chain (`lghW`);
  `byte_op_has(x)`, `of_list_gate_has(x)` alike (`bohW`, `olgW`).
* `reserved_rec_name(x)`: `lit_guard_has`, `pin_range_has(x, 14, 21)`
  (`natOpNames`), `pin_range_has(x, 21, 29)` (`natDivModNames`), `byte_op_has`,
  `of_list_gate_has`, in the twin's order.
-/

open ConRon.Arena
open Std.WP
open scoped Lean.Order

set_option experimental.vcgen true

namespace L.Stubs

open L.Arena L.Ind

/-! ## The models -/

/-- A pin read in a filled table, below slot `51`. -/
theorem pinAtW_eq {m : Mem} {i : Word} (h0 : pinW m 0 ≠ 0) (hi : i.toNat < 51) :
    pinAtW m i = some ([pinW m (1 + i.toNat)], m) := by
  have h52 : ¬ 52 ≤ i := fun h => by have := UInt64.le_iff_toNat_le.mp h; simp at this; omega
  have h66 : ¬ 66 ≤ i := fun h => by have := UInt64.le_iff_toNat_le.mp h; simp at this; omega
  have h51 : i ≠ 51 := fun e => by subst e; simp at hi
  unfold pinAtW
  rw [ite_eq_right h0, ite_eq_right h66, ite_eq_right h51, ite_eq_right h52]
  have e : rdW (m.arr64 PINS) (1 + i) = pinW m (1 + i.toNat) := by
    simp only [rdW, pinW]
    congr 2
    rw [UInt64.toNat_add]; simp; omega
  rw [e]

/-- A pin read in a filled table, slots `52‥65` (words `73‥86`). -/
theorem pinAtW_eqLit {m : Mem} {i : Word} (h0 : pinW m 0 ≠ 0) (hlo : 52 ≤ i.toNat) (hi : i.toNat < 66) :
    pinAtW m i = some ([pinW m (21 + i.toNat)], m) := by
  have h66 : ¬ 66 ≤ i := fun h => by have := UInt64.le_iff_toNat_le.mp h; simp at this; omega
  have h51 : i ≠ 51 := fun e => by subst e; simp at hlo
  have h52 : 52 ≤ i := UInt64.le_iff_toNat_le.mpr (by simpa using hlo)
  unfold pinAtW
  rw [ite_eq_right h0, ite_eq_right h66, ite_eq_right h51, ite_eq_left h52]
  have e : rdW (m.arr64 PINS) (21 + i) = pinW m (21 + i.toNat) := by
    simp only [rdW, pinW]
    congr 2
    rw [UInt64.toNat_add]; simp; omega
  rw [e]

/-- A pin read in an empty table aborts. -/
theorem pinAtW_none {m : Mem} {i : Word} (h0 : pinW m 0 = 0) : pinAtW m i = none := by
  unfold pinAtW; rw [ite_eq_left h0]

/-- The model of `pin_range_has(x, k, hi)`. -/
l_model prh_spec (p : Prog) (hp : p.lookup "pin_range_has" = some pinRangeHas)
    (hpin : p.lookup "pin_at" = some pinAtL)
  fns [hp ↦ prhW]
  specs [pinAt_specW p hpin n]
  grind [arena_grind, ind_grind]

/-- The model of `lit_guard_has(x)`: the fourteen literal-guard pins (`pin_at(1)`, `(2)`, `(3)`,
`(5)`, `(52)`, `(7)`‥`(9)`, `(54)`, `(56)`‥`(60)`). -/
l_model lgh_spec (p : Prog) (hp : p.lookup "lit_guard_has" = some litGuardHas)
    (hpin : p.lookup "pin_at" = some pinAtL)
  fns [hp ↦ lghW]
  specs [pinAt_specW p hpin n]
  grind [arena_grind, ind_grind]

/-- The model of `byte_op_has(x)`: pins 64, 65, 60. -/
l_model boh_spec (p : Prog) (hp : p.lookup "byte_op_has" = some byteOpHas)
    (hpin : p.lookup "pin_at" = some pinAtL)
  fns [hp ↦ bohW]
  specs [pinAt_specW p hpin n]
  grind [arena_grind, ind_grind]

/-- The model of `of_list_gate_has(x)`: pins 6, 12. -/
l_model olg_spec (p : Prog) (hp : p.lookup "of_list_gate_has" = some ofListGateHas)
    (hpin : p.lookup "pin_at" = some pinAtL)
  fns [hp ↦ olgW]
  specs [pinAt_specW p hpin n]
  grind [arena_grind, ind_grind]

/-- The model of `reserved_rec_bool(x)`: `Bool` and its two constructors (pins 29, 30, 31). -/
l_model rrb_spec (p : Prog) (hp : p.lookup "reserved_rec_bool" = some reservedRecBoolL)
    (hpin : p.lookup "pin_at" = some pinAtL)
  fns [hp ↦ rrbW]
  specs [pinAt_specW p hpin n]
  grind [arena_grind, ind_grind]

/-- The model of `reserved_rec_name(x)`. -/
l_model rrn_spec (p : Prog) (hp : p.lookup "reserved_rec_name" = some reservedRecNameL)
    (hlg : p.lookup "lit_guard_has" = some litGuardHas)
    (hpr : p.lookup "pin_range_has" = some pinRangeHas)
    (hbo : p.lookup "byte_op_has" = some byteOpHas)
    (hol : p.lookup "of_list_gate_has" = some ofListGateHas)
    (hrb : p.lookup "reserved_rec_bool" = some reservedRecBoolL)
    (hpin : p.lookup "pin_at" = some pinAtL)
  fns [hp ↦ rrnW]
  specs [lgh_spec p hlg hpin n, prh_spec p hpr hpin n, boh_spec p hbo hpin n,
    olg_spec p hol hpin n, rrb_spec p hrb hpin n]
  grind [arena_grind, ind_grind]

/-- The model of `nat_op_name(x)`: pins 14‥20, then 21‥28, then the byte operations', then the
of-list gate's. -/
l_model non_spec (p : Prog) (hp : p.lookup "nat_op_name" = some natOpNameL)
    (hpr : p.lookup "pin_range_has" = some pinRangeHas)
    (hbo : p.lookup "byte_op_has" = some byteOpHas)
    (hol : p.lookup "of_list_gate_has" = some ofListGateHas)
    (hpin : p.lookup "pin_at" = some pinAtL)
  fns [hp ↦ nonW]
  specs [prh_spec p hpr hpin n, boh_spec p hbo hpin n, olg_spec p hol hpin n]
  grind [arena_grind, ind_grind]

/-! ## What the models answer -/

/-- **What `pin_range_has` answers**: `1` iff `x` is a pin in slots `k ‥ hi - 1`, else `0`; the
memory unchanged. -/
theorem prhW_iff (n : Nat) : ∀ (m m' : Mem) (x k hi r : Word), hi.toNat ≤ 51 →
    prhW n m x k hi = some (r, m') →
    m = m' ∧ r ≤ 1 ∧ (r ≠ 0 ↔ ∃ i, k.toNat ≤ i ∧ i < hi.toNat ∧ pinW m (1 + i) = x) := by
  induction n with
  | zero => intro m m' x k hi r _ h; rw [prhW.eq_1] at h; cases h
  | succ n ih =>
    intro m m' x k hi r h51 h
    by_cases hk : hi ≤ k
    · rw [prhW.arm1 n m x k hi hk] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have := UInt64.le_iff_toNat_le.mp hk
      exact ⟨rfl, by decide, by simp only [ne_eq, not_true_eq_false, false_iff]; omega⟩
    rw [prhW.arm2 n m x k hi hk] at h
    have hk' : k.toNat < hi.toNat := by
      have := UInt64.not_le.mp hk; exact UInt64.lt_iff_toNat_lt.mp this
    by_cases h0 : pinW m 0 = 0
    · rw [pinAtW_none h0, prhW.k_pin_at.none] at h; cases h
    rw [pinAtW_eq h0 (by omega)] at h
    by_cases he : pinW m (1 + k.toNat) = x
    · rw [prhW.k_pin_at.arm1 n x k hi [pinW m (1 + k.toNat)] m he] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨rfl, by decide, fun _ => ⟨k.toNat, Nat.le_refl _, hk', he⟩, fun _ => by decide⟩
    rw [prhW.k_pin_at.arm2 n x k hi [pinW m (1 + k.toNat)] m he] at h
    have hk1 : (k + 1).toNat = k.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    obtain ⟨hm, hr, hiff⟩ := ih m m' x (k + 1) hi r h51 h
    refine ⟨hm, hr, hiff.trans ?_⟩
    rw [hk1]
    constructor
    · rintro ⟨i, h1, h2, h3⟩; exact ⟨i, by omega, h2, h3⟩
    · rintro ⟨i, h1, h2, h3⟩
      rcases Nat.lt_or_ge k.toNat i with hl | hl
      · exact ⟨i, by omega, h2, h3⟩
      · have : i = k.toNat := by omega
        subst this; exact absurd h3 he

/-- What `reserved_from` from `j` answers. -/
theorem resFromW_iff (n : Nat) : ∀ (m : Mem) (x j r : Word), j.toNat ≤ 16 →
    resFromW n m x j = some r →
    r ≤ 1 ∧ (r ≠ 0 ↔ ∃ i, j.toNat ≤ i ∧ i < 16 ∧ pinW m (55 + i) = x) := by
  induction n with
  | zero => intro m x j r _ h; simp [resFromW] at h
  | succ n ih =>
    intro m x j r hj h
    rw [resFromW_step] at h
    by_cases h16 : 16 ≤ j
    · rw [ite_eq_left h16] at h; cases Option.some.inj h
      have := UInt64.le_iff_toNat_le.mp h16
      simp only [UInt64.reduceToNat] at this
      refine ⟨by decide, by simp only [ne_eq, not_true_eq_false, false_iff]; omega⟩
    rw [ite_eq_right h16] at h
    have hj' : j.toNat < 16 := by
      have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h16)
      simpa using this
    have e55 : (55 + j).toNat = 55 + j.toNat := by rw [UInt64.toNat_add]; simp; omega
    have hw : rdW (m.arr64 PINS) (55 + j) = pinW m (55 + j.toNat) := by simp [rdW, pinW, e55]
    by_cases he : rdW (m.arr64 PINS) (55 + j) = x
    · rw [ite_eq_left he] at h; cases Option.some.inj h
      refine ⟨by decide, ?_⟩
      exact ⟨fun _ => ⟨j.toNat, Nat.le_refl _, hj', hw ▸ he⟩, fun _ => by decide⟩
    rw [ite_eq_right he] at h
    have hj1 : (j + 1).toNat = j.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    obtain ⟨hr, hiff⟩ := ih m x (j + 1) r (by omega) h
    refine ⟨hr, hiff.trans ?_⟩
    rw [hj1]
    constructor
    · rintro ⟨i, h1, h2, h3⟩; exact ⟨i, by omega, h2, h3⟩
    · rintro ⟨i, h1, h2, h3⟩
      rcases Nat.lt_or_ge j.toNat i with hl | hl
      · exact ⟨i, by omega, h2, h3⟩
      · have : i = j.toNat := by omega
        subst this; exact absurd (hw ▸ h3) he

theorem resContW_iff {n : Nat} {m : Mem} {x r : Word} (h : resContW n m x = some r) :
    r ≤ 1 ∧ (r ≠ 0 ↔ ∃ i, i < 16 ∧ pinW m (55 + i) = x) := by
  cases n with
  | zero => simp [resContW] at h
  | succ n =>
    rw [resContW_step] at h
    obtain ⟨h0, h⟩ := of_ite_none h
    obtain ⟨hr, hiff⟩ := resFromW_iff n m x 0 r (by simp) h
    exact ⟨hr, hiff.trans (by simp)⟩

/-- A two-way answer with the memory unchanged. -/
theorem ite_some_eq {c : Prop} [Decidable c] {a b r : Word} {m m' : Mem}
    (h : (if c then some (a, m) else some (b, m)) = some (r, m')) :
    m = m' ∧ ((c ∧ r = a) ∨ (¬ c ∧ r = b)) := by
  by_cases hc : c <;> simp_all

/-- The literal-guard pins' words (`litGuardNames`). -/
def lgWords (m : Mem) : List Word :=
  [pinW m 2, pinW m 3, pinW m 4, pinW m 6, pinW m 73, pinW m 8, pinW m 9, pinW m 10, pinW m 75,
    pinW m 77, pinW m 78, pinW m 79, pinW m 80, pinW m 81]

/-- The byte operations' pins' words (`byteOpNames`). -/
def boWords (m : Mem) : List Word := [pinW m 85, pinW m 86, pinW m 81]

/-- The of-list gate's pins' words (`ofListGateNames`). -/
def olWords (m : Mem) : List Word := [pinW m 7, pinW m 13]

theorem lghW_iff {m m' : Mem} {x r : Word} (h : lghW m x = some (r, m')) :
    m = m' ∧ r ≤ 1 ∧ (r ≠ 0 ↔ x ∈ lgWords m) := by
  by_cases h0 : pinW m 0 = 0
  · rw [lghW.arm1, pinAtW_none h0, lghW.k_pin_at.none] at h; cases h
  simp (disch := decide) only [lghW.arm1, pinAtW_eq h0, pinAtW_eqLit h0, lghW.k_pin_at.arm1,
    lghW.k_pin_at_2.arm1, lghW.k_pin_at_3.arm1, lghW.k_pin_at_4.arm1, lghW.k_pin_at_5.arm1,
    lghW.k_pin_at_6.arm1, lghW.k_pin_at_7.arm1, lghW.k_pin_at_8.arm1, lghW.k_pin_at_9.arm1,
    lghW.k_pin_at_10.arm1, lghW.k_pin_at_11.arm1, lghW.k_pin_at_12.arm1, lghW.k_pin_at_13.arm1,
    lghW.k_pin_at_14, List.headD_cons, UInt64.reduceToNat, Nat.reduceAdd] at h
  obtain ⟨rfl, hc | hc⟩ := ite_some_eq h <;> obtain ⟨hc, rfl⟩ := hc
  · refine ⟨rfl, by decide, ?_⟩; simp only [lgWords, List.mem_cons, List.not_mem_nil, or_false]; simpa using hc
  · refine ⟨rfl, by decide, ?_⟩; simp only [lgWords, List.mem_cons, List.not_mem_nil, or_false]; simpa using hc

theorem bohW_iff {m m' : Mem} {x r : Word} (h : bohW m x = some (r, m')) :
    m = m' ∧ r ≤ 1 ∧ (r ≠ 0 ↔ x ∈ boWords m) := by
  by_cases h0 : pinW m 0 = 0
  · rw [bohW.arm1, pinAtW_none h0, bohW.k_pin_at.none] at h; cases h
  simp (disch := decide) only [bohW.arm1, pinAtW_eqLit h0, bohW.k_pin_at.arm1,
    bohW.k_pin_at_2.arm1, bohW.k_pin_at_3, List.headD_cons, UInt64.reduceToNat,
    Nat.reduceAdd] at h
  obtain ⟨rfl, hc | hc⟩ := ite_some_eq h <;> obtain ⟨hc, rfl⟩ := hc
  · refine ⟨rfl, by decide, ?_⟩; simp only [boWords, List.mem_cons, List.not_mem_nil, or_false]; simpa using hc
  · refine ⟨rfl, by decide, ?_⟩; simp only [boWords, List.mem_cons, List.not_mem_nil, or_false]; simpa using hc

theorem olgW_iff {m m' : Mem} {x r : Word} (h : olgW m x = some (r, m')) :
    m = m' ∧ r ≤ 1 ∧ (r ≠ 0 ↔ x ∈ olWords m) := by
  by_cases h0 : pinW m 0 = 0
  · rw [olgW.arm1, pinAtW_none h0, olgW.k_pin_at.none] at h; cases h
  simp (disch := decide) only [olgW.arm1, pinAtW_eq h0, olgW.k_pin_at.arm1, olgW.k_pin_at_2,
    List.headD_cons, UInt64.reduceToNat, Nat.reduceAdd] at h
  obtain ⟨rfl, hc | hc⟩ := ite_some_eq h <;> obtain ⟨hc, rfl⟩ := hc
  · refine ⟨rfl, by decide, ?_⟩; simp only [olWords, List.mem_cons, List.not_mem_nil, or_false]; simpa using hc
  · refine ⟨rfl, by decide, ?_⟩; simp only [olWords, List.mem_cons, List.not_mem_nil, or_false]; simpa using hc

/-- The six lists' words, as the twin reads them. -/
def rrnIn (m : Mem) (x : Word) : Prop :=
  x ∈ lgWords m ∨
  (∃ i, 14 ≤ i ∧ i < 21 ∧ pinW m (1 + i) = x) ∨
  (∃ i, 21 ≤ i ∧ i < 29 ∧ pinW m (1 + i) = x) ∨
  x ∈ boWords m ∨ x ∈ olWords m ∨
  x ∈ [pinW m 30, pinW m 31, pinW m 32]

theorem rrbW_iff {m m' : Mem} {x r : Word} (h : rrbW m x = some (r, m')) :
    m = m' ∧ r ≤ 1 ∧ (r ≠ 0 ↔ x ∈ [pinW m 30, pinW m 31, pinW m 32]) := by
  by_cases h0 : pinW m 0 = 0
  · rw [rrbW.arm1, pinAtW_none h0, rrbW.k_pin_at.none] at h; cases h
  simp (disch := decide) only [rrbW.arm1, pinAtW_eq h0, rrbW.k_pin_at, rrbW.k_pin_at_2,
    rrbW.k_pin_at_3.arm1, List.headD_cons, UInt64.reduceToNat, Nat.reduceAdd] at h
  repeat' split at h
  all_goals
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨rfl, ?_⟩
    by_cases e3 : x = pinW m 32 <;> simp_all

theorem rrnW_iff {n : Nat} {m m' : Mem} {x r : Word} (h : rrnW n m x = some (r, m')) :
    m = m' ∧ r ≤ 1 ∧ (r ≠ 0 ↔ rrnIn m x) := by
  cases n with
  | zero => rw [rrnW.eq_1] at h; cases h
  | succ n =>
  rw [rrnW.arm1] at h
  rcases h2 : lghW m x with _ | ⟨r2, m2⟩
  · rw [h2, rrnW.k_lit_guard_has.none] at h; cases h
  rw [h2] at h
  obtain ⟨rfl, -, i2⟩ := lghW_iff h2
  by_cases c2 : r2 ≠ 0
  · rw [rrnW.k_lit_guard_has.arm1 _ _ _ _ c2] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, by decide, ⟨fun _ => .inl (i2.mp c2), fun _ => by decide⟩⟩
  rw [rrnW.k_lit_guard_has.arm2 _ _ _ _ (by simpa using c2)] at h
  rcases h3 : prhW n m x 14 21 with _ | ⟨r3, m3⟩
  · rw [h3, rrnW.k_pin_range_has.none] at h; cases h
  rw [h3] at h
  obtain ⟨rfl, -, i3⟩ := prhW_iff n m _ x 14 21 r3 (by decide) h3
  by_cases c3 : r3 ≠ 0
  · rw [rrnW.k_pin_range_has.arm1 _ _ _ _ c3] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, by decide, ⟨fun _ => .inr (.inl (by simpa using i3.mp c3)), fun _ => by decide⟩⟩
  rw [rrnW.k_pin_range_has.arm2 _ _ _ _ (by simpa using c3)] at h
  rcases h4 : prhW n m x 21 29 with _ | ⟨r4, m4⟩
  · rw [h4, rrnW.k_pin_range_has_2.none] at h; cases h
  rw [h4] at h
  obtain ⟨rfl, -, i4⟩ := prhW_iff n m _ x 21 29 r4 (by decide) h4
  by_cases c4 : r4 ≠ 0
  · rw [rrnW.k_pin_range_has_2.arm1 _ _ _ c4] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, by decide,
      ⟨fun _ => .inr (.inr (.inl (by simpa using i4.mp c4))), fun _ => by decide⟩⟩
  rw [rrnW.k_pin_range_has_2.arm2 _ _ _ (by simpa using c4)] at h
  rcases h5 : bohW m x with _ | ⟨r5, m5⟩
  · rw [h5, rrnW.k_byte_op_has.none] at h; cases h
  rw [h5] at h
  obtain ⟨rfl, -, i5⟩ := bohW_iff h5
  by_cases c5 : r5 ≠ 0
  · rw [rrnW.k_byte_op_has.arm1 _ _ _ c5] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, by decide, ⟨fun _ => .inr (.inr (.inr (.inl (i5.mp c5)))), fun _ => by decide⟩⟩
  rw [rrnW.k_byte_op_has.arm2 _ _ _ (by simpa using c5)] at h
  rcases h6 : olgW m x with _ | ⟨r6, m6⟩
  · rw [h6, rrnW.k_of_list_gate_has.none] at h; cases h
  rw [h6] at h
  obtain ⟨rfl, -, i6⟩ := olgW_iff h6
  by_cases c6 : r6 ≠ 0
  · rw [rrnW.k_of_list_gate_has.arm1 _ _ _ c6] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, by decide,
      ⟨fun _ => .inr (.inr (.inr (.inr (.inl (i6.mp c6))))), fun _ => by decide⟩⟩
  rw [rrnW.k_of_list_gate_has.arm2 _ _ _ (by simpa using c6)] at h
  obtain ⟨hm, hr, i7⟩ := rrbW_iff h
  refine ⟨hm, hr, i7.trans ?_⟩
  simp only [rrnIn]
  have n2 := mt i2.mpr c2
  have n3 := mt i3.mpr c3
  have n4 := mt i4.mpr c4
  have n5 := mt i5.mpr c5
  have n6 := mt i6.mpr c6
  simp only [UInt64.reduceToNat] at n3 n4 ⊢
  constructor
  · intro e; exact .inr (.inr (.inr (.inr (.inr e))))
  · rintro (e | e | e | e | e | e)
    · exact absurd e n2
    · exact absurd e n3
    · exact absurd e n4
    · exact absurd e n5
    · exact absurd e n6
    · exact e

/-! ## `nat_op_name(x)` -/

/-- What `nat_op_name` reads, as the twin's four lists. -/
def nonIn (m : Mem) (x : Word) : Prop :=
  (∃ i, 14 ≤ i ∧ i < 29 ∧ pinW m (1 + i) = x) ∨ x ∈ boWords m ∨ x ∈ olWords m

theorem nonW_iff {n : Nat} {m m' : Mem} {x r : Word} (h : nonW n m x = some (r, m')) :
    m = m' ∧ r ≤ 1 ∧ (r ≠ 0 ↔ nonIn m x) := by
  cases n with
  | zero => rw [nonW.eq_1] at h; cases h
  | succ n =>
  rw [nonW.arm1] at h
  rcases h3 : prhW n m x 14 21 with _ | ⟨r3, m3⟩
  · rw [h3, nonW.k_pin_range_has.none] at h; cases h
  rw [h3] at h
  obtain ⟨rfl, -, i3⟩ := prhW_iff n m _ x 14 21 r3 (by decide) h3
  simp only [UInt64.reduceToNat] at i3
  by_cases c3 : r3 ≠ 0
  · rw [nonW.k_pin_range_has.arm1 _ _ _ _ c3] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨i, h1, h2, h3⟩ := i3.mp c3
    exact ⟨rfl, by decide, ⟨fun _ => .inl ⟨i, h1, by omega, h3⟩, fun _ => by decide⟩⟩
  rw [nonW.k_pin_range_has.arm2 _ _ _ _ (by simpa using c3)] at h
  rcases h4 : prhW n m x 21 29 with _ | ⟨r4, m4⟩
  · rw [h4, nonW.k_pin_range_has_2.none] at h; cases h
  rw [h4] at h
  obtain ⟨rfl, -, i4⟩ := prhW_iff n m _ x 21 29 r4 (by decide) h4
  simp only [UInt64.reduceToNat] at i4
  by_cases c4 : r4 ≠ 0
  · rw [nonW.k_pin_range_has_2.arm1 _ _ _ c4] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨i, h1, h2, h3⟩ := i4.mp c4
    exact ⟨rfl, by decide, ⟨fun _ => .inl ⟨i, by omega, h2, h3⟩, fun _ => by decide⟩⟩
  rw [nonW.k_pin_range_has_2.arm2 _ _ _ (by simpa using c4)] at h
  rcases h5 : bohW m x with _ | ⟨r5, m5⟩
  · rw [h5, nonW.k_byte_op_has.none] at h; cases h
  rw [h5] at h
  obtain ⟨rfl, -, i5⟩ := bohW_iff h5
  by_cases c5 : r5 ≠ 0
  · rw [nonW.k_byte_op_has.arm1 _ _ _ c5] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, by decide, ⟨fun _ => .inr (.inl (i5.mp c5)), fun _ => by decide⟩⟩
  rw [nonW.k_byte_op_has.arm2 _ _ _ (by simpa using c5)] at h
  obtain ⟨hm, hr, i6⟩ := olgW_iff h
  refine ⟨hm, hr, i6.trans ⟨fun e => .inr (.inr e), ?_⟩⟩
  rintro (⟨i, h1, h2, h3⟩ | e | e)
  · rcases Nat.lt_or_ge i 21 with hl | hl
    · exact absurd (i3.mpr ⟨i, h1, hl, h3⟩) c3
    · exact absurd (i4.mpr ⟨i, hl, h2, h3⟩) c4
  · exact absurd (i5.mpr e) c5
  · exact e

theorem nonW_flag {n : Nat} {m m' : Mem} {x r : Word} (h : nonW n m x = some (r, m')) :
    pinW m 0 ≠ 0 := by
  intro h0
  cases n with
  | zero => rw [nonW.eq_1] at h; cases h
  | succ n =>
  rw [nonW.arm1] at h
  cases n with
  | zero => rw [prhW.eq_1, nonW.k_pin_range_has.none] at h; cases h
  | succ n =>
    rw [prhW.arm2 _ _ _ _ _ (by decide), pinAtW_none h0, prhW.k_pin_at.none,
      nonW.k_pin_range_has.none] at h
    cases h

/-- The certified operations' pins (14‥20), as the twin's `contains`. -/
theorem natOps_contains {m : Mem} {a : AState} (hF : PinsFull m a.pins) {x : Word}
    (hx : x.toNat < 2 ^ 32) :
    [(decI (pinW m 15) : NIdx), decI (pinW m 16), decI (pinW m 17), decI (pinW m 18),
      decI (pinW m 19), decI (pinW m 20), decI (pinW m 21)].contains (decI x) = true ↔
      ∃ i, 14 ≤ i ∧ i < 21 ∧ pinW m (1 + i) = x := by
  have lt : ∀ i, i < 51 → (pinW m (1 + i)).toNat < 2 ^ 32 := hF.names_lt
  have c3 := contains_map_decI_iff (k := .name) (ws := [pinW m 15, pinW m 16, pinW m 17,
      pinW m 18, pinW m 19, pinW m 20, pinW m 21]) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lt 14 (by decide)
    · exact lt 15 (by decide)
    · exact lt 16 (by decide)
    · exact lt 17 (by decide)
    · exact lt 18 (by decide)
    · exact lt 19 (by decide)
    · exact lt 20 (by decide)) hx
  simp only [List.map_cons, List.map_nil] at c3
  rw [c3]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (e | e | e | e | e | e | e)
    · exact ⟨14, by decide, by decide, e.symm⟩
    · exact ⟨15, by decide, by decide, e.symm⟩
    · exact ⟨16, by decide, by decide, e.symm⟩
    · exact ⟨17, by decide, by decide, e.symm⟩
    · exact ⟨18, by decide, by decide, e.symm⟩
    · exact ⟨19, by decide, by decide, e.symm⟩
    · exact ⟨20, by decide, by decide, e.symm⟩
  · rintro ⟨i, h1, h2, rfl⟩
    have : i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- The div/mod operations' pins (21‥28), as the twin's `contains`. -/
theorem natDms_contains {m : Mem} {a : AState} (hF : PinsFull m a.pins) {x : Word}
    (hx : x.toNat < 2 ^ 32) :
    [(decI (pinW m 22) : NIdx), decI (pinW m 23), decI (pinW m 24), decI (pinW m 25),
      decI (pinW m 26), decI (pinW m 27), decI (pinW m 28), decI (pinW m 29)].contains (decI x) = true ↔
      ∃ i, 21 ≤ i ∧ i < 29 ∧ pinW m (1 + i) = x := by
  have lt : ∀ i, i < 51 → (pinW m (1 + i)).toNat < 2 ^ 32 := hF.names_lt
  have c4 := contains_map_decI_iff (k := .name) (ws := [pinW m 22, pinW m 23, pinW m 24,
      pinW m 25, pinW m 26, pinW m 27, pinW m 28, pinW m 29]) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact lt 21 (by decide)
    · exact lt 22 (by decide)
    · exact lt 23 (by decide)
    · exact lt 24 (by decide)
    · exact lt 25 (by decide)
    · exact lt 26 (by decide)
    · exact lt 27 (by decide)
    · exact lt 28 (by decide)) hx
  simp only [List.map_cons, List.map_nil] at c4
  rw [c4]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (e | e | e | e | e | e | e | e)
    · exact ⟨21, by decide, by decide, e.symm⟩
    · exact ⟨22, by decide, by decide, e.symm⟩
    · exact ⟨23, by decide, by decide, e.symm⟩
    · exact ⟨24, by decide, by decide, e.symm⟩
    · exact ⟨25, by decide, by decide, e.symm⟩
    · exact ⟨26, by decide, by decide, e.symm⟩
    · exact ⟨27, by decide, by decide, e.symm⟩
    · exact ⟨28, by decide, by decide, e.symm⟩
  · rintro ⟨i, h1, h2, rfl⟩
    have : i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem byteOpNames_run {m : Mem} {a : AState} (hF : PinsFull m a.pins) :
    byteOpNames.run a = .ok ((boWords m).map (fun w => (decI w : NIdx)), a) := by
  simp [byteOpNames, byteArraySizeName, byteArrayGetAsNatName, pinByteArraySize,
    pinByteArrayGetAsNat, pinUInt8OfNat, PIN_BYTE_ARRAY_SIZE, PIN_BYTE_ARRAY_GET_AS_NAT,
    PIN_UINT8_OF_NAT, StateT.run_bind, pinAt_runLit hF, L.Arena.except_ok_bind, boWords] <;> rfl

theorem ofListGateNames_run {m : Mem} {a : AState} (hF : PinsFull m a.pins) :
    ofListGateNames.run a = .ok ((olWords m).map (fun w => (decI w : NIdx)), a) := by
  simp [ofListGateNames, pinStringOfList, pinCharOfNat, PIN_STRING_OF_LIST, PIN_CHAR_OF_NAT,
    StateT.run_bind, pinAt_run hF, L.Arena.except_ok_bind, olWords] <;> rfl

/-- A pin word of a literal slot is a handle. -/
theorem lits_lt' {m : Mem} {a : AState} (hF : PinsFull m a.pins) (k : Nat) (h1 : 73 ≤ k) (h2 : k < 87) :
    (pinW m k).toNat < 2 ^ 32 := by
  have := hF.lits_lt (k - 73) (by omega); rwa [show 73 + (k - 73) = k by omega] at this

theorem boWords_lt {m : Mem} {a : AState} (hF : PinsFull m a.pins) : ∀ w ∈ boWords m, w.toNat < 2 ^ 32 := by
  intro w hw
  simp only [boWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> exact lits_lt' hF _ (by decide) (by decide)

theorem olWords_lt {m : Mem} {a : AState} (hF : PinsFull m a.pins) : ∀ w ∈ olWords m, w.toNat < 2 ^ 32 := by
  intro w hw
  simp only [olWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact hF.names_lt 6 (by decide)
  · exact hF.names_lt 12 (by decide)

theorem lgWords_lt {m : Mem} {a : AState} (hF : PinsFull m a.pins) : ∀ w ∈ lgWords m, w.toNat < 2 ^ 32 := by
  intro w hw
  have lt : ∀ i, i < 51 → (pinW m (1 + i)).toNat < 2 ^ 32 := hF.names_lt
  simp only [lgWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lt 1 (by decide)
  · exact lt 2 (by decide)
  · exact lt 3 (by decide)
  · exact lt 5 (by decide)
  · exact lits_lt' hF _ (by decide) (by decide)
  · exact lt 7 (by decide)
  · exact lt 8 (by decide)
  · exact lt 9 (by decide)
  all_goals exact lits_lt' hF _ (by decide) (by decide)

/-- **The twin's `natOpName` on a filled table**: a pure read, `true` iff `x` is one of pins
14‥28. -/
theorem natOpName_run {m : Mem} {a : AState} (hF : PinsFull m a.pins) (x : Word)
    (hx : x.toNat < 2 ^ 32) :
    ∃ b, (natOpName (decI x)).run a = .ok (b, a) ∧ (b = true ↔ nonIn m x) := by
  have c3 := natOps_contains hF hx
  have c4 := natDms_contains hF hx
  have c5 := contains_map_decI_iff (k := .name) (boWords_lt hF) hx
  have c6 := contains_map_decI_iff (k := .name) (olWords_lt hF) hx
  simp only [natOpName, StateT.run_bind, L.Ind.natOpNames_run hF, except_ok_bind]
  by_cases b3 : [(decI (pinW m 15) : NIdx), decI (pinW m 16), decI (pinW m 17), decI (pinW m 18),
      decI (pinW m 19), decI (pinW m 20), decI (pinW m 21)].contains (decI x) = true
  · simp only [b3, ↓reduceIte]
    obtain ⟨i, h1, h2, h3⟩ := c3.mp b3
    exact ⟨true, rfl, by simp only [true_iff]; exact .inl ⟨i, h1, by omega, h3⟩⟩
  simp only [b3, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, L.Ind.natDivModNames_run hF,
    except_ok_bind]
  by_cases b4 : [(decI (pinW m 22) : NIdx), decI (pinW m 23), decI (pinW m 24), decI (pinW m 25),
      decI (pinW m 26), decI (pinW m 27), decI (pinW m 28), decI (pinW m 29)].contains (decI x) = true
  · simp only [b4, ↓reduceIte]
    obtain ⟨i, h1, h2, h3⟩ := c4.mp b4
    exact ⟨true, rfl, by simp only [true_iff]; exact .inl ⟨i, by omega, h2, h3⟩⟩
  simp only [b4, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, byteOpNames_run hF,
    except_ok_bind]
  by_cases b5 : ((boWords m).map (fun w => (decI w : NIdx))).contains (decI x) = true
  · simp only [b5, ↓reduceIte]
    exact ⟨true, rfl, by simp only [true_iff]; exact .inr (.inl (c5.mp b5))⟩
  simp only [b5, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, ofListGateNames_run hF,
    except_ok_bind]
  refine ⟨_, rfl, c6.trans ⟨fun e => .inr (.inr e), ?_⟩⟩
  rintro (⟨i, h1, h2, h3⟩ | e | e)
  · rcases Nat.lt_or_ge i 21 with hl | hl
    · exact absurd (c3.mpr ⟨i, h1, hl, h3⟩) b3
    · exact absurd (c4.mpr ⟨i, hl, h2, h3⟩) b4
  · exact absurd (c5.mpr e) b5
  · exact e

/-- **`nat_op_name(x)` refines `natOpName`** under the stage relation: the memory and the twin's
state are unchanged, and the word is nonzero exactly when the twin answers `true`. -/
@[refines ConRon.Arena.natOpName]
theorem natOpName_sim {p : Prog} (hp : p.lookup "nat_op_name" = some natOpNameL)
    (hpr : p.lookup "pin_range_has" = some pinRangeHas)
    (hbo : p.lookup "byte_op_has" = some byteOpHas)
    (hol : p.lookup "of_list_gate_has" = some ofListGateHas) (hpin : p.lookup "pin_at" = some pinAtL)
    (n : Nat) {vis : Word} {fe : IFEnv} {m : Mem} {a : AState} {w : Word}
    (hS : StageR vis fe m a) (hw : w.toNat < 2 ^ 32) :
    Sim (callW p n "nat_op_name" [w] m) (natOpName (decI w)) a
      (fun r b m' a' => m' = m ∧ a' = a ∧ (r.headD 0 ≠ 0 ↔ b = true)) := by
  intro r m' hc
  cases n with
  | zero => simp [callW_zero] at hc
  | succ k =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (non_spec p hp hpr hbo hol hpin (k + 1) _ w) hc
  simp only at hW
  obtain ⟨hm, -, hiff⟩ := nonW_iff hW
  have hF := hS.check.pins.full (nonW_flag hW)
  obtain ⟨b, hrun, hb⟩ := natOpName_run hF w hw
  exact ⟨b, a, hrun, hm.symm, rfl, hiff.trans hb.symm⟩

/-! ## The twin side -/

theorem litGuardNames_run {m : Mem} {a : AState} (hF : PinsFull m a.pins) :
    litGuardNames.run a = .ok ((lgWords m).map (fun w => (decI w : NIdx)), a) := by
  simp [litGuardNames, pinNat, pinNatZero, pinNatSucc, pinString, pinStringOfByteArray, pinList,
    pinListNil, pinListCons, pinByteArray, pinByteArrayMk, pinArray, pinArrayMk, pinUInt8,
    pinUInt8OfNat, PIN_NAT, PIN_NAT_ZERO, PIN_NAT_SUCC, PIN_STRING, PIN_STRING_OF_BYTE_ARRAY,
    PIN_LIST, PIN_LIST_NIL, PIN_LIST_CONS, PIN_BYTE_ARRAY, PIN_BYTE_ARRAY_MK, PIN_ARRAY,
    PIN_ARRAY_MK, PIN_UINT8, PIN_UINT8_OF_NAT, StateT.run_bind, pinAt_run hF, pinAt_runLit hF,
    except_ok_bind, lgWords] <;> rfl

/-- **The twin's `reservedRecName` on a filled table**: a pure read, `true` iff `x` is one of the
four lists' words. -/
theorem reservedRecName_run {m : Mem} {a : AState} (hF : PinsFull m a.pins) (x : Word)
    (hx : x.toNat < 2 ^ 32) :
    ∃ b, (reservedRecName (decI x)).run a = .ok (b, a) ∧ (b = true ↔ rrnIn m x) := by
  have lt : ∀ i, i < 51 → (pinW m (1 + i)).toNat < 2 ^ 32 := hF.names_lt
  have c2 := contains_map_decI_iff (k := .name) (lgWords_lt hF) hx
  have c3 := natOps_contains hF hx
  have c4 := natDms_contains hF hx
  have c5 := contains_map_decI_iff (k := .name) (boWords_lt hF) hx
  have c6 := contains_map_decI_iff (k := .name) (olWords_lt hF) hx
  have c7 := contains_map_decI_iff (k := .name) (ws := [pinW m 30, pinW m 31, pinW m 32]) (by
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact lt 29 (by decide)
    · exact lt 30 (by decide)
    · exact lt 31 (by decide)) hx
  simp only [List.map_cons, List.map_nil] at c7
  simp only [reservedRecName, StateT.run_bind, litGuardNames_run hF, except_ok_bind]
  by_cases b2 : ((lgWords m).map (fun w => (decI w : NIdx))).contains (decI x) = true
  · simp only [b2, ↓reduceIte]
    exact ⟨true, rfl, by simp only [rrnIn, true_iff]; exact .inl (c2.mp b2)⟩
  simp only [b2, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, L.Ind.natOpNames_run hF,
    except_ok_bind]
  by_cases b3 : [(decI (pinW m 15) : NIdx), decI (pinW m 16), decI (pinW m 17), decI (pinW m 18),
      decI (pinW m 19), decI (pinW m 20), decI (pinW m 21)].contains (decI x) = true
  · simp only [b3, ↓reduceIte]
    exact ⟨true, rfl, by simp only [rrnIn, true_iff]; exact .inr (.inl (c3.mp b3))⟩
  simp only [b3, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, L.Ind.natDivModNames_run hF,
    except_ok_bind]
  by_cases b4 : [(decI (pinW m 22) : NIdx), decI (pinW m 23), decI (pinW m 24), decI (pinW m 25),
      decI (pinW m 26), decI (pinW m 27), decI (pinW m 28), decI (pinW m 29)].contains (decI x) = true
  · simp only [b4, ↓reduceIte]
    exact ⟨true, rfl, by simp only [rrnIn, true_iff]; exact .inr (.inr (.inl (c4.mp b4)))⟩
  simp only [b4, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, byteOpNames_run hF,
    except_ok_bind]
  by_cases b5 : ((boWords m).map (fun w => (decI w : NIdx))).contains (decI x) = true
  · simp only [b5, ↓reduceIte]
    exact ⟨true, rfl, by simp only [rrnIn, true_iff]; exact .inr (.inr (.inr (.inl (c5.mp b5))))⟩
  simp only [b5, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, ofListGateNames_run hF,
    except_ok_bind]
  by_cases b6 : ((olWords m).map (fun w => (decI w : NIdx))).contains (decI x) = true
  · simp only [b6, ↓reduceIte]
    exact ⟨true, rfl, by
      simp only [rrnIn, true_iff]; exact .inr (.inr (.inr (.inr (.inl (c6.mp b6)))))⟩
  simp only [b6, Bool.false_eq_true, ↓reduceIte]
  have e7 : (reservedRecBool (decI x)).run a = .ok ([(decI (pinW m 30) : NIdx), decI (pinW m 31),
      decI (pinW m 32)].contains (decI x), a) := by
    simp only [reservedRecBool, pinBool, pinBoolTrue, pinBoolFalse, PIN_BOOL, PIN_BOOL_TRUE,
      PIN_BOOL_FALSE, StateT.run_bind, pinAt_run hF _ (show 29 < 51 by decide),
      except_ok_bind, List.contains_cons, List.contains_nil, Bool.or_false]
    by_cases h1 : ((decI x : NIdx) == decI (pinW m 30)) = true
    · simp only [h1, ↓reduceIte, Bool.true_or]; rfl
    simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.false_or, StateT.run_bind,
      pinAt_run hF _ (show 30 < 51 by decide), except_ok_bind]
    by_cases h2 : ((decI x : NIdx) == decI (pinW m 31)) = true
    · simp only [h2, ↓reduceIte, Bool.true_or]; rfl
    simp only [h2, Bool.false_eq_true, ↓reduceIte, Bool.false_or, StateT.run_bind,
      pinAt_run hF _ (show 31 < 51 by decide), except_ok_bind]
    rfl
  refine ⟨_, e7, c7.trans ?_⟩
  simp only [rrnIn]
  constructor
  · intro e; exact .inr (.inr (.inr (.inr (.inr e))))
  · rintro (e | e | e | e | e | e)
    · exact absurd (c2.mpr e) b2
    · exact absurd (c3.mpr e) b3
    · exact absurd (c4.mpr e) b4
    · exact absurd (c5.mpr e) b5
    · exact absurd (c6.mpr e) b6
    · exact e

/-! ## The refinement -/

/-- What `reserved_rec_name`'s spec needs of the program. -/
structure RrnProg (p : Prog) : Prop where
  rrn : p.lookup "reserved_rec_name" = some reservedRecNameL
  lg : p.lookup "lit_guard_has" = some litGuardHas
  pr : p.lookup "pin_range_has" = some pinRangeHas
  bo : p.lookup "byte_op_has" = some byteOpHas
  ol : p.lookup "of_list_gate_has" = some ofListGateHas
  rb : p.lookup "reserved_rec_bool" = some reservedRecBoolL
  pin : p.lookup "pin_at" = some pinAtL

theorem rrnW_flag {n : Nat} {m m' : Mem} {x r : Word} (h : rrnW n m x = some (r, m')) :
    pinW m 0 ≠ 0 := by
  intro h0
  cases n with
  | zero => rw [rrnW.eq_1] at h; cases h
  | succ n =>
  rw [rrnW.arm1] at h
  rw [lghW.arm1, pinAtW_none h0, lghW.k_pin_at.none, rrnW.k_lit_guard_has.none] at h; cases h

/-- **`reserved_rec_name(x)` refines `reservedRecName`** under the stage relation: the memory and
the twin's state are unchanged, and the word is `1` exactly when the twin answers `true`. -/
@[refines ConRon.Arena.reservedRecName]
theorem reservedRecName_refines {p : Prog} (hP : RrnProg p) (_dn : NIdx → Option ConLeche.Name)
    (vis : Word) (fe : IFEnv) (x : Word) (hx : H x) :
    RefAM p "reserved_rec_name" [x] (StageR vis fe) (reservedRecName (decI x))
      (KeepPost vis fe decW0B) := by
  refine CallRef.refAM (CallRef.of_succ fun k m a r m' hS hc => ?_)
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (rrn_spec p hP.rrn hP.lg hP.pr hP.bo hP.ol hP.rb hP.pin (k + 1) _ x) hc
  simp only at hW
  obtain ⟨hm, hr, hiff⟩ := rrnW_iff hW
  have hF := hS.check.pins.full (rrnW_flag hW)
  obtain ⟨b, hrun, hb⟩ := reservedRecName_run hF x hx
  refine ⟨b, a, hrun, ?_⟩
  rw [← hm]
  refine ⟨hS, IWGrow.refl _, ?_, UInt64.le_iff_toNat_le.mp hr⟩
  cases b with
  | true => simpa using hiff.mpr (hb.mp rfl)
  | false =>
    have : ¬ rrnIn m x := fun e => by simpa using hb.mpr e
    simpa using mt hiff.mp this

end L.Stubs
