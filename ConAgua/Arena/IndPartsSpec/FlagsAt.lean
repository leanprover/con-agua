module

public import ConAgua.Arena.IndParts
public import ConAgua.Arena.IndDecStab
import ConAgua.Arena.GrindAttr
import ConAgua.Arena.IndGrindAttr
import ConAgua.L.GrindAttr
import Std.WP.Tactic
import Std.WP.Triple.SpecLemmas
import all ConAgua.Arena.IndParts
import ConAgua.L.WordOff
import ConAgua.L.ModelGen
import ConAgua.Arena.SimLib
import ConAgua.Arena.IndPartsSpec.RulePrefixAt
import ConAgua.Arena.IndPartsSpec.IndPartsProg2
import ConAgua.Arena.IndInstallSpec.PartsAt
import ConAgua.Arena.RecClassSpec.CloseLams

@[expose] public section

/-!
# FlagsAt: `ConRon.Arena.BlockShape.derivedFlags`, `ConRon.Arena.BlockShape.flagsAt`, `ConRon.Arena.BlockShape.boundedProp`

The feature flags of a shape record, as flags words (`flagsOfWord`): the generated models of
`block_shape_derived_flags`, `block_shape_flags_at` and `block_shape_bounded_prop`, and their
refinement theorems.
-/

noncomputable section

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena

/-- **`block_shape_derived_flags`'s model `dfW`** (generated, read-only). -/
l_model dfW_spec (p : Prog) (hd : p.lookup "block_shape_derived_flags" = some blockShapeDerivedFlags)
  fns [hd ↦ dfW ro]
  grind [arena_grind]

/-- **`block_shape_flags_at`'s model `faW`** (generated, read-only). -/
l_model faW_spec (p : Prog) (hd : p.lookup "block_shape_derived_flags" = some blockShapeDerivedFlags)
    (hf : p.lookup "block_shape_flags_at" = some blockShapeFlagsAt)
  fns [hf ↦ faW ro]
  specs [dfW_spec p hd n]
  grind [arena_grind]

/-- **`block_shape_bounded_prop`'s model `bpW`** (generated, read-only). -/
l_model bpW_spec (p : Prog) (hd : p.lookup "block_shape_derived_flags" = some blockShapeDerivedFlags)
    (hf : p.lookup "block_shape_flags_at" = some blockShapeFlagsAt)
    (hb : p.lookup "block_shape_bounded_prop" = some blockShapeBoundedProp)
  fns [hb ↦ bpW ro]
  specs [faW_spec p hd hf n]
  grind [arena_grind]

/-- **`block_shape_no_rules`'s model `bnrW`** (generated, read-only). -/
l_model bnrW_spec (p : Prog) (hn : p.lookup "block_shape_no_rules" = some blockShapeNoRules)
  fns [hn ↦ bnrW ro]
  grind [arena_grind]

/-! ## Flags words -/

/-- A Boolean as the word `u64(·)` makes of it. -/
def bw (b : Bool) : Word := if b then 1 else 0

theorem bw_lt (b : Bool) : bw b < 2 := by cases b <;> decide

theorem bw_ne_zero (b : Bool) : (bw b != 0) = b := by cases b <;> decide

/-- The flags word L builds from the five bits. -/
theorem flagsOfWord_bw (a b c d e : Bool) :
    flagsOfWord (32 + bw a + 2 * bw b + 4 * bw c + 8 * bw d + 16 * bw e) = some ⟨a, b, c, d, e⟩ := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- The default flags' word. -/
theorem flagsOfWord_32 : flagsOfWord 32 = some default := by decide

/-- A present flags word's `isImpredicative` is its bit `1`. -/
theorem flagsOfWord_imp {w : Word} {f : ConLeche.IndFlags} (h : flagsOfWord w = some f) :
    (w &&& 1 ≠ 0) ↔ f.isImpredicative = true := by
  unfold flagsOfWord at h
  split at h
  · cases h
  · cases h; simp

/-- A present flags word's `isK` is its bit `2`. -/
theorem flagsOfWord_isK {w : Word} {f : ConLeche.IndFlags} (h : flagsOfWord w = some f) :
    (w &&& 2 ≠ 0) ↔ f.isK = true := by
  unfold flagsOfWord at h
  split at h
  · cases h
  · cases h; simp

/-- A present flags word's `hasProjections` is its bit `4`. -/
theorem flagsOfWord_proj {w : Word} {f : ConLeche.IndFlags} (h : flagsOfWord w = some f) :
    (w &&& 4 ≠ 0) ↔ f.hasProjections = true := by
  unfold flagsOfWord at h
  split at h
  · cases h
  · cases h; simp

/-! ## Reads of a record decoded below the tops -/

/-- A number decoded below the top at `a + b`: the word L reads at `a + b`. -/
theorem rdT {m : Mem} {a b : Word} {v : Nat} (h : iwN (truncM m) (a.toNat + b.toNat) = some v) :
    rdW (m.arr64 IW) (a + b) = UInt64.ofNat v ∧ v < 2 ^ 64 := by
  have hT : iwTop m < 2 ^ 64 := (rdW (m.arr64 CTL) 200).toNat_lt
  have := partsIwLt h
  obtain ⟨h1, h2, -⟩ := partsIwRd h (w := a + b) (by rw [UInt64.toNat_add]; simp; omega)
  exact ⟨h1, h2⟩

/-- A Boolean decoded below the top at `a + b`: `u64(IW[a + b] != 0)` is its word. -/
theorem rdTB {m : Mem} {a b : Word} {x : Bool} (h : iwB (truncM m) (a.toNat + b.toNat) = some x) :
    (if rdW (m.arr64 IW) (a + b) ≠ 0 then (1 : Word) else 0) = bw x ∧
      (rdW (m.arr64 IW) (a + b) = 0 ↔ x = false) := by
  have hT : iwTop m < 2 ^ 64 := (rdW (m.arr64 CTL) 200).toNat_lt
  simp only [iwB, bool?, Option.map_eq_some_iff] at h
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨hi, hw'⟩ := truncM_iw_get hw
  simp only [iwA, aread_apply] at hw'
  rw [rdW_of_get? (by rw [UInt64.toNat_add]; simp; omega) hw']
  by_cases h0 : w = 0 <;> simp [h0, bw]

/-! ## `block_shape_derived_flags` -/

theorem dfW_j1_eq {m : Mem} {q : Word} {K : Nat} {P Lg : Bool}
    (hk : rdW (m.arr64 IW) (q + 1) = UInt64.ofNat K) (hK : K < 2 ^ 64)
    (h8 : (if rdW (m.arr64 IW) (q + 8) ≠ 0 then (1 : Word) else 0) = bw P)
    (h7 : (if rdW (m.arr64 IW) (q + 7) ≠ 0 then (1 : Word) else 0) = bw Lg) (a b : Bool) :
    dfW.j1 q (bw a) (bw b) m = some (32 + bw P + 2 * bw (if K == 1 then (if P then b else false) else false)
      + 4 * bw a + 8 * bw a + 16 * bw Lg) := by
  have e1 : (UInt64.ofNat K = 1) ↔ K = 1 := by
    constructor
    · intro h; have := congrArg UInt64.toNat h; rw [UInt64.toNat_ofNat_of_lt' hK] at this; simpa using this
    · rintro rfl; rfl
  unfold dfW.j1 dfW.j2
  rw [h8, h7, hk]
  by_cases hK1 : K = 1
  · have : UInt64.ofNat K = 1 := e1.mpr hK1
    cases P <;> cases b <;> simp [hK1, bw]
  · have : UInt64.ofNat K ≠ 1 := fun h => hK1 (e1.mp h)
    simp [this, hK1, bw]

theorem ofNat_eq_zero_iff {x : Nat} (hx : x < 2 ^ 64) : UInt64.ofNat x = 0 ↔ x = 0 := by
  constructor
  · intro h; have := congrArg UInt64.toNat h; rw [UInt64.toNat_ofNat_of_lt' hx] at this; simpa using this
  · rintro rfl; rfl

theorem ofNat_eq_one_iff {x : Nat} (hx : x < 2 ^ 64) : UInt64.ofNat x = 1 ↔ x = 1 := by
  constructor
  · intro h; have := congrArg UInt64.toNat h; rw [UInt64.toNat_ofNat_of_lt' hx] at this; simpa using this
  · rintro rfl; rfl

theorem if_ofNat_zero {x : Nat} (hx : x < 2 ^ 64) :
    (if UInt64.ofNat x = 0 then (1 : Word) else 0) = bw (x == 0) := by
  by_cases h : x = 0 <;> simp [h, bw, ofNat_eq_zero_iff hx]

/-- `block_shape_derived_flags` does not abort. -/
theorem dfW_some (m : Mem) (q i : Word) : ∃ w, dfW m q i = some w := by
  unfold dfW dfW.j1 dfW.j2; split <;> (try split) <;> (try split) <;> (try split) <;> simp

/-- `block_shape_flags_at` does not abort. -/
theorem faW_some (m : Mem) (q i : Word) : ∃ w, faW m q i = some w := by
  unfold faW; split
  · split <;> simp
  · exact dfW_some m q i

/-- **`block_shape_derived_flags` is `BlockShape.derivedFlags`**, as a flags word. -/
theorem dfW_ok {m : Mem} {q i w : Word} {bs : BlockShape}
    (hq : decBS (truncM m) q.toNat = some bs) (h : dfW m q i = some w) :
    flagsOfWord w = some (bs.derivedFlags i.toNat) := by
  obtain ⟨hmem, -, -, -, -, hlg, hpr⟩ := decBS_some hq
  obtain ⟨o, l, ho, hl, hd, -⟩ := partsAt decMS_mono hmem
  have hd' : decPL (truncM m) (decMS (truncM m)) o.toNat l.toNat = some bs.members := hd
  have hk : bs.members.length = l.toNat := decPL_length _ hd'
  have r0 : rdW (m.arr64 IW) q = o := by
    have := (partsIwRd ho rfl).1; rw [this]; simp
  have r1 : rdW (m.arr64 IW) (q + 1) = UInt64.ofNat l.toNat := (rdT (b := 1) (by simpa using hl)).1
  have b8 := rdTB (a := q) (b := 8) (by simpa using hpr)
  have b7 := rdTB (a := q) (b := 7) (by simpa using hlg)
  rw [L.ofNat_toNat] at r1
  have hj1 := @dfW_j1_eq m q l.toNat bs.isProp bs.large (by rw [r1]; simp) l.toNat_lt b8.1 b7.1
  simp only [BlockShape.derivedFlags, hk]
  by_cases hi : i < rdW (m.arr64 IW) (q + 1)
  · rw [r1] at hi
    have hi' : i.toNat < l.toNat := UInt64.lt_iff_toNat_lt.mp hi
    obtain ⟨v, ms, hv, hms, hget⟩ := decPL_get _ _ _ hd' i.toNat hi'
    have rv := rdT (a := o) (b := i) hv
    obtain ⟨-, -, hnI, hct⟩ := decMS_some hms
    obtain ⟨co, cl, hco, hcl, hdc⟩ := decAt_some hct
    have vb := rv.2
    have ev : (UInt64.ofNat v).toNat = v := UInt64.toNat_ofNat_of_lt' vb
    have r3 := rdT (a := UInt64.ofNat v) (b := 3) (by rw [ev]; simpa using hcl)
    have r1' := rdT (a := UInt64.ofNat v) (b := 1) (by rw [ev]; simpa using hnI)
    have hcll := decPL_length _ hdc
    rw [hget]
    by_cases hc1 : cl = 1
    · obtain ⟨cp, c, hcp, hcn, hc0⟩ := decPL_get _ _ _ hdc 0 (by omega)
      have hc : ms.ctors = [c] := by
        rcases hcs : ms.ctors with _ | ⟨c', _ | ⟨_, _⟩⟩ <;> rw [hcs] at hcll hc0 <;> simp at hcll hc0 <;> try omega
        rw [hc0]
      simp only [hc]
      have r2 := rdT (a := UInt64.ofNat v) (b := 2) (by rw [ev]; simpa using hco)
      have cob := r2.2
      have rcp := partsIwRd (w := UInt64.ofNat co) (by simpa using hcp) (UInt64.toNat_ofNat_of_lt' cob)
      have hcl1 : (UInt64.ofNat cl : Word) = 1 := by rw [hc1]; rfl
      have ecp : (UInt64.ofNat cp).toNat = cp := UInt64.toNat_ofNat_of_lt' rcp.2.1
      simp only [decCN, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hcn
      obtain ⟨-, -, -, -, nf, hnf, rfl⟩ := hcn
      have rnf := rdT (a := UInt64.ofNat cp) (b := 1) (by rw [ecp]; simpa using hnf)
      rw [dfW.arm1 m q i (by rw [r1]; exact hi) (by rw [r0, rv.1, r3.1, hcl1]), r0, rv.1, r1'.1,
        r2.1, rcp.1, rnf.1, if_ofNat_zero r1'.2, if_ofNat_zero rnf.2, hj1] at h
      cases h
      simp only [flagsOfWord_bw]
    · rw [dfW.arm2 m q i (by rw [r1]; exact hi) (by
          rw [r0, rv.1, r3.1]; intro h; exact hc1 ((ofNat_eq_one_iff r3.2).mp h)),
        show (0 : Word) = bw false from rfl, hj1] at h
      cases h
      have : ∀ c, ms.ctors ≠ [c] := fun c h => by rw [h] at hcll; simp at hcll; omega
      match hcs : ms.ctors with
      | [c] => exact absurd hcs (this c)
      | [] => simp [flagsOfWord_bw]
      | _ :: _ :: _ => simp [flagsOfWord_bw]
  · rw [dfW.arm3 m q i hi, show (0 : Word) = bw false from rfl, hj1] at h
    cases h
    rw [r1] at hi
    have : bs.members[i.toNat]? = none := by
      rw [List.getElem?_eq_none_iff, hk]; exact UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hi)
    simp [this, flagsOfWord_bw]

/-! ## `block_shape_flags_at`, `block_shape_bounded_prop` -/

/-- A flags slice decoded below the top: word `j` of it is a flags word for element `j`. -/
theorem decFL_get {m : Mem} {o l : Nat} {fl : List ConLeche.IndFlags}
    (h : decFL (truncM m) o l = some fl) (j : Nat) (hj : j < l) :
    ∃ w, iwA (truncM m) (o + j) = some w ∧ fl[j]? = flagsOfWord w := by
  have hlen : fl.length = l := by simpa using mapM_opt_length _ _ _ h
  have hg := mapM_opt_get _ (List.range l) fl h j (by simpa using hj)
  simp only [List.getElem_range, Option.bind_eq_bind, Option.bind_eq_some_iff] at hg
  obtain ⟨w, hw, hf⟩ := hg
  exact ⟨w, hw, by rw [List.getElem?_eq_getElem (by omega), hf]⟩

/-- **`block_shape_flags_at` is `BlockShape.flagsAt`**, as a flags word. -/
theorem faW_ok {m : Mem} {q i w : Word} {bs : BlockShape}
    (hq : decBS (truncM m) q.toNat = some bs) (h : faW m q i = some w) :
    flagsOfWord w = some (bs.flagsAt i.toNat) := by
  have hT : iwTop m < 2 ^ 64 := (rdW (m.arr64 CTL) 200).toNat_lt
  have hf := decBS_flags hq
  simp only [decBF, bind, Option.bind_eq_some_iff] at hf
  obtain ⟨b, hb, o, ho, l, hl, hf⟩ := hf
  have b9 := rdTB (a := q) (b := 9) (by simpa using hb)
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false, pure, Option.some.injEq] at hf
    rw [faW.arm3 m q i (b9.2.mpr rfl)] at h
    rw [dfW_ok hq h, BlockShape.flagsAt, ← hf]
  | true =>
    simp only [ite_true, Option.bind_eq_some_iff, pure, Option.some.injEq] at hf
    obtain ⟨fl, hfl, hfe⟩ := hf
    have hlen : fl.length = l := by simpa using mapM_opt_length _ _ _ hfl
    have r10 := rdT (a := q) (b := 10) (by simpa using ho)
    have r11 := rdT (a := q) (b := 11) (by simpa using hl)
    have h9 : rdW (m.arr64 IW) (q + 9) ≠ 0 := fun h0 => by simpa using b9.2.mp h0
    rw [BlockShape.flagsAt, ← hfe]
    by_cases hi : i < rdW (m.arr64 IW) (q + 11)
    · rw [faW.arm1 m q i h9 hi, r10.1] at h
      cases h
      rw [r11.1] at hi
      have hi' : i.toNat < l := by
        have := UInt64.lt_iff_toNat_lt.mp hi; rwa [UInt64.toNat_ofNat_of_lt' r11.2] at this
      obtain ⟨w', hw', hfw⟩ := decFL_get hfl i.toNat hi'
      obtain ⟨hlt, hw''⟩ := truncM_iw_get hw'
      simp only [iwA, aread_apply] at hw''
      rw [rdW_of_get? (by rw [UInt64.toNat_add, UInt64.toNat_ofNat_of_lt' r10.2]; simp; omega) hw'']
      simp only [List.getD_eq_getElem?_getD, hfw]
      cases e : flagsOfWord w' with
      | none => rw [e] at hfw; rw [List.getElem?_eq_getElem (by omega)] at hfw; cases hfw
      | some x => simp
    · rw [faW.arm2 m q i h9 hi] at h
      cases h
      rw [r11.1] at hi
      have hi' : l ≤ i.toNat := by
        have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hi); rwa [UInt64.toNat_ofNat_of_lt' r11.2] at this
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show fl.length ≤ i.toNat by omega),
        Option.getD_none]
      exact flagsOfWord_32

/-- **`block_shape_bounded_prop` is `BlockShape.boundedProp`**, as a word. -/
theorem bpW_ok {m : Mem} {q w : Word} {bs : BlockShape}
    (hq : decBS (truncM m) q.toNat = some bs) (h : bpW m q = some w) :
    w = bw bs.boundedProp := by
  obtain ⟨-, -, -, -, -, hlg, hpr⟩ := decBS_some hq
  have b8 := rdTB (a := q) (b := 8) (by simpa using hpr)
  have b7 := rdTB (a := q) (b := 7) (by simpa using hlg)
  unfold BlockShape.boundedProp
  by_cases h8 : rdW (m.arr64 IW) (q + 8) = 0
  · rw [bpW.arm1 m q h8] at h; cases h; simp [b8.2.mp h8, bw]
  have hP : bs.isProp = true := by cases e : bs.isProp <;> simp_all
  by_cases h7 : rdW (m.arr64 IW) (q + 7) ≠ 0
  · rw [bpW.arm2 m q h8 h7] at h; cases h
    have hL : bs.large = true := by cases e : bs.large <;> simp_all
    simp [hP, hL, bw]
  have hL : bs.large = false := b7.2.mp (by simpa using h7)
  rw [bpW.arm3 m q h8 (by simpa using h7)] at h
  rcases hf : faW m q 0 with _ | f
  · rw [hf] at h; cases h
  rw [hf] at h
  have hfo := faW_ok hq hf
  have himp := flagsOfWord_imp hfo
  rw [UInt64.toNat_zero] at himp
  simp only [bpW.k_block_shape_flags_at] at h
  simp only [hP, hL, ite_true, Bool.false_eq_true, ite_false]
  split at h
  · rename_i hb; cases h; simp [himp.mp hb, bw]
  · rename_i hb; cases h
    have : (bs.flagsAt 0).isImpredicative = false := by
      cases e : (bs.flagsAt 0).isImpredicative
      · rfl
      · exact absurd (himp.mpr e) hb
    simp [this, bw]

/-- **`block_shape_no_rules` is `BlockShape.noRules`**, as a word. -/
theorem bnrW_ok {m : Mem} {q w : Word} {bs : BlockShape}
    (hq : decBS (truncM m) q.toNat = some bs) (h : bnrW m q = some w) :
    w = bw bs.noRules := by
  obtain ⟨-, -, -, -, -, hlg, -⟩ := decBS_some hq
  have b7 := rdTB (a := q) (b := 7) (by simpa using hlg)
  have hf := decBS_flags hq
  simp only [decBF, bind, Option.bind_eq_some_iff] at hf
  obtain ⟨b, hb, o, ho, l, hl, hf⟩ := hf
  have b9 := rdTB (a := q) (b := 9) (by simpa using hb)
  unfold BlockShape.noRules
  by_cases h9 : rdW (m.arr64 IW) (q + 9) = 0
  · rw [bnrW.arm2 m q h9] at h; cases h
    have : b = false := b9.2.mp h9
    subst this
    simp only [Bool.false_eq_true, ite_false, pure, Option.some.injEq] at hf
    rw [← hf]; rfl
  · rw [bnrW.arm1 m q h9] at h; cases h
    have : b = true := by cases e : b <;> simp_all
    subst this
    simp only [ite_true, Option.bind_eq_some_iff, pure, Option.some.injEq] at hf
    obtain ⟨fl, -, hfe⟩ := hf
    rw [← hfe]
    by_cases h7 : rdW (m.arr64 IW) (q + 7) = 0
    · have : bs.large = false := b7.2.mp h7
      simp [this, h7, bw]
    · have : bs.large = true := by cases e : bs.large <;> simp_all
      simp [this, h7, bw]

/-! ## The refinement theorems -/

/-- **`block_shape_derived_flags` refines `BlockShape.derivedFlags`**: a shape record decoded below
the tops; the result a flags word for member `i`'s derived flags. -/
@[refines ConRon.Arena.BlockShape.derivedFlags]
theorem blockShapeDerivedFlags_refines (p : Prog)
    (hd : p.lookup "block_shape_derived_flags" = some blockShapeDerivedFlags) (n : Nat) (s₀ : St)
    (q i : Word) (bs : BlockShape) (hq : DecB (fun m => decBS m q.toNat) s₀.mem bs) :
    ⦃fun s => s = s₀⦄ invoke p (exec p n) "block_shape_derived_flags" [q, i]
    ⦃fun r s' => LocEq s' s₀ ∧ s'.mem = s₀.mem ∧
      flagsOfWord (r.headD 0) = some (bs.derivedFlags i.toNat); ⊤⦄ :=
  triple_post (dfW_spec p hd n s₀ q i) fun _ _ ⟨hl, hm, h⟩ => ⟨hl, hm, dfW_ok hq h⟩

/-- **`block_shape_flags_at` refines `BlockShape.flagsAt`**: a flags word for member `i`'s
flags. -/
@[refines ConRon.Arena.BlockShape.flagsAt]
theorem blockShapeFlagsAt_refines (p : Prog)
    (hd : p.lookup "block_shape_derived_flags" = some blockShapeDerivedFlags)
    (hf : p.lookup "block_shape_flags_at" = some blockShapeFlagsAt) (n : Nat) (s₀ : St)
    (q i : Word) (bs : BlockShape) (hq : DecB (fun m => decBS m q.toNat) s₀.mem bs) :
    ⦃fun s => s = s₀⦄ invoke p (exec p n) "block_shape_flags_at" [q, i]
    ⦃fun r s' => LocEq s' s₀ ∧ s'.mem = s₀.mem ∧
      flagsOfWord (r.headD 0) = some (bs.flagsAt i.toNat); ⊤⦄ :=
  triple_post (faW_spec p hd hf n s₀ q i) fun _ _ ⟨hl, hm, h⟩ => ⟨hl, hm, faW_ok hq h⟩

/-- **`block_shape_bounded_prop` refines `BlockShape.boundedProp`**. -/
@[refines ConRon.Arena.BlockShape.boundedProp]
theorem blockShapeBoundedProp_refines (p : Prog)
    (hd : p.lookup "block_shape_derived_flags" = some blockShapeDerivedFlags)
    (hf : p.lookup "block_shape_flags_at" = some blockShapeFlagsAt)
    (hb : p.lookup "block_shape_bounded_prop" = some blockShapeBoundedProp) (n : Nat) (s₀ : St)
    (q : Word) (bs : BlockShape) (hq : DecB (fun m => decBS m q.toNat) s₀.mem bs) :
    ⦃fun s => s = s₀⦄ invoke p (exec p n) "block_shape_bounded_prop" [q]
    ⦃fun r s' => LocEq s' s₀ ∧ s'.mem = s₀.mem ∧ r.headD 0 = bw bs.boundedProp; ⊤⦄ :=
  triple_post (bpW_spec p hd hf hb n s₀ q) fun _ _ ⟨hl, hm, h⟩ => ⟨hl, hm, bpW_ok hq h⟩

/-- **`block_shape_no_rules` refines `BlockShape.noRules`**. -/
@[refines ConRon.Arena.BlockShape.noRules]
theorem blockShapeNoRules_refines (p : Prog)
    (hn : p.lookup "block_shape_no_rules" = some blockShapeNoRules) (n : Nat) (s₀ : St)
    (q : Word) (bs : BlockShape) (hq : DecB (fun m => decBS m q.toNat) s₀.mem bs) :
    ⦃fun s => s = s₀⦄ invoke p (exec p n) "block_shape_no_rules" [q]
    ⦃fun r s' => LocEq s' s₀ ∧ s'.mem = s₀.mem ∧ r.headD 0 = bw bs.noRules; ⊤⦄ :=
  triple_post (bnrW_spec p hn n s₀ q) fun _ _ ⟨hl, hm, h⟩ => ⟨hl, hm, bnrW_ok hq h⟩

end L.Ind

end
