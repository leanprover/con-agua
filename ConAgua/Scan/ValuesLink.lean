module

public import ConAgua.Scan.WordLink
public import ConAgua.Scan.Values
import ConAgua.Census.Attr
public import ConLeche.Verify.Scan.Proof.Kit
import ConAgua.Scan.KeyLink
import ConAgua.Scan.LeafLink
import ConAgua.Scan.Link
import ConAgua.Scan.LitLink
import ConAgua.Scan.StrBody
import ConLeche.Verify.Scan.Proof.Scalars
import Std.Tactic.BVDecide.Normalize.Prop
import all ConAgua.Scan.Key
import all ConAgua.Scan.Leaves
import all ConAgua.Scan.Values

@[expose] public section

/-!
# The value scanners against con-leche's originals

`slot_nat`, `scan_quoted_nat`, `scan_binder_info`, `scan_hints` (`ConAgua.Scan.Values`'s models,
against `ConLeche.Frontend.{slotNat omitted — inlined everywhere, scanQuotedNat, scanBinderInfo,
scanHints}`). Each proof follows the leaf links' style: `byteAt_lt_iff` is the one new bridging
fact (`byteAt_pos_iff`'s `byteAt`/`byteW` equality, plus the bound every model condition also
carries, `pos < len(IN.u8)`, which `byteAt`'s "`0` past the end" makes automatic either way), and
`matchLit_eq_N_words` is `LitLink.matchLitN_eq_isPrefixOf` reused against `WORDS` instead of
`LITS`. `scan_hints`' proof additionally composes `LeafLink.keyEnd_toUInt64_eq`,
`KeyLink.keyAt_eq_keyAtN`/`valueAt_eq_valueAtN`, and the two `keyEnd_ne_zero_*` facts that supply
`keyAt_eq_keyAtN`'s in-bounds hypothesis.

`scan_nat_list`'s link (end and item count) is `ConAgua.Scan.natList_link` in `RecordsLink.lean`.
-/

namespace ConAgua.Scan

open ConLeche.Frontend
open L (Word)
open L.Scan.Values (slotNatN quotedNatN binderInfoN hintsN WORDS natListN natListEntryN)
open L.Scan.Values.hintsN (hintsObjN hintsNumN)
open L.Scan.Lit (matchLitN)
open L.Scan.Key (keyAtN valueAtN)
open L.Scan.Leaves (numEndN skipDigitsN skipWsN keyEndN)
open L.Scan.Utf8 (byteW)

/-! ## The `WORDS` literal match, reusing `LitLink`'s generic `matchLitN_eq_isPrefixOf` -/

theorem WORDS_ne_zero : ∀ j (h : j < WORDS.length), WORDS[j] ≠ 0 := by decide

theorem matchLit_eq_N_words (b : ByteArray) (i : USize) (hsize : b.size < USize.size) (s : String)
    (o n : Nat) (hs : (WORDS.drop o).take n = lit s) (hL : o + n ≤ WORDS.length)
    (hlen : s.toUTF8.size < USize.size) :
    matchLit b i s.toUTF8 0 = matchLitN b.data i.toNat WORDS o n 0 := by
  rw [matchLit_lit b i s hlen, matchLitN_eq_isPrefixOf _ _ _ _ _ _ hL WORDS_ne_zero, ← hs]
  simp [tailAt, bytes_eq_of_size_lt hsize]

theorem lit_default : (WORDS.drop 0).take 8 = lit "default\"" := by rw [lit_eq_toByteArray]; rfl
theorem lit_implicit : (WORDS.drop 8).take 9 = lit "implicit\"" := by rw [lit_eq_toByteArray]; rfl
theorem lit_strictImplicit : (WORDS.drop 17).take 15 = lit "strictImplicit\"" := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_instImplicit : (WORDS.drop 32).take 13 = lit "instImplicit\"" := by
  rw [lit_eq_toByteArray]; rfl
theorem lit_abbrev : (WORDS.drop 45).take 7 = lit "abbrev\"" := by rw [lit_eq_toByteArray]; rfl
theorem lit_opaque : (WORDS.drop 52).take 7 = lit "opaque\"" := by rw [lit_eq_toByteArray]; rfl

/-! ## The slow paths: the decoded text against the spellings -/

section slow
open L.Scan.Esc

theorem escLit_default : escLit 391 7 = "default" := by decide
theorem escLit_implicit : escLit 398 8 = "implicit" := by decide
theorem escLit_strictImplicit : escLit 406 14 = "strictImplicit" := by decide
theorem escLit_instImplicit : escLit 420 12 = "instImplicit" := by decide
theorem escLit_abbrev : escLit 432 6 = "abbrev" := by decide
theorem escLit_opaque : escLit 294 6 = "opaque" := by decide

theorem binderInfo_ofString_isSome (s : String) :
    (BinderInfoRec.ofString? s).isSome = true ↔
      (s = "default" ∨ s = "implicit" ∨ s = "strictImplicit" ∨ s = "instImplicit") := by
  unfold BinderInfoRec.ofString?
  split <;> simp_all

theorem hints_ofString_isSome (s : String) :
    (HintsRec.ofString? s).isSome = true ↔ (s = "abbrev" ∨ s = "opaque") := by
  unfold HintsRec.ofString?
  split <;> simp_all

theorem ofNat_ite_ne (c : Prop) [Decidable c] : UInt64.ofNat (if c then 1 else 0) ≠ 0 ↔ c := by
  by_cases h : c <;> simp [h]

/-- `spell_slow`'s test of a decoded text, for each kind `k`. -/
theorem spell_test (b : Array UInt8) (i e : Word) (s : String)
    (hd : decN b (i + 1).toNat (e - 1).toNat = .ok s) :
    (UInt64.ofNat (escDigitsN b (i + 1).toNat (e - 1).toNat) ≠ 0 ↔ (decimalValue? s).isSome) ∧
    ((L.Scan.Values.escW b i e 391 7 ≠ 0 ∨ L.Scan.Values.escW b i e 398 8 ≠ 0 ∨
        L.Scan.Values.escW b i e 406 14 ≠ 0 ∨ L.Scan.Values.escW b i e 420 12 ≠ 0) ↔
      (BinderInfoRec.ofString? s).isSome) ∧
    ((L.Scan.Values.escW b i e 432 6 ≠ 0 ∨ L.Scan.Values.escW b i e 294 6 ≠ 0) ↔
      (HintsRec.ofString? s).isSome) := by
  rw [binderInfo_ofString_isSome, hints_ofString_isSome]
  simp only [L.Scan.Values.escW, escEqN, escDigitsN, hd, ← escLit_default, ← escLit_implicit,
    ← escLit_strictImplicit, ← escLit_instImplicit, ← escLit_abbrev, ← escLit_opaque]
  simp only [ofNat_ite_ne]
  simp

/-- `spellSlowN` is `0` or the string's end, except at kind `3`. -/
theorem spellSlowN_cases (b : Array UInt8) (i k : Word) (hk : k ≠ 3) :
    L.Scan.Str.scanStringN b i ≠ 0 → ¬ 18446744073709551613 ≤ L.Scan.Str.scanStringN b i →
    L.Scan.Values.spellSlowN b i k = 0 ∨
      L.Scan.Values.spellSlowN b i k = L.Scan.Str.scanStringN b i := by
  intro _ _
  unfold L.Scan.Values.spellSlowN
  repeat' split
  all_goals simp_all

/-- At kind `3`, on a string that decodes: `badHexW` or the string's end. -/
theorem spellSlowN_cases3 (b : Array UInt8) (i : Word) :
    L.Scan.Str.scanStringN b i ≠ 0 → ¬ 18446744073709551613 ≤ L.Scan.Str.scanStringN b i →
    L.Scan.Values.spellSlowN b i 3 = L.Scan.badHexW ∨
      L.Scan.Values.spellSlowN b i 3 = L.Scan.Str.scanStringN b i := by
  intro h0 h1
  unfold L.Scan.Values.spellSlowN
  simp only [h0, h1, ite_false, show (3 : Word) ≠ 2 by decide, ite_true]
  split <;> simp

/-- `spellSlowN`'s answer on a decoded text, by kind. -/
theorem spellSlow_T (b : Array UInt8) (i k : Word) (s : String) (e : Word)
    (hd : decN b (i + 1).toNat (e - 1).toNat = .ok s) (h0 : e ≠ 0) (hb : ¬ 18446744073709551613 ≤ e)
    (hse : L.Scan.Str.scanStringN b i = e) :
    (k = 2 → (L.Scan.Values.spellSlowN b i k ≠ 0 ↔ (decimalValue? s).isSome)) ∧
    (k = 0 → (L.Scan.Values.spellSlowN b i k ≠ 0 ↔ (BinderInfoRec.ofString? s).isSome)) ∧
    (k = 1 → (L.Scan.Values.spellSlowN b i k ≠ 0 ↔ (HintsRec.ofString? s).isSome)) := by
  obtain ⟨t2, t0, t1⟩ := spell_test b i e s hd
  unfold L.Scan.Values.spellSlowN
  rw [hse]
  simp only [h0, hb, ite_false]
  refine ⟨?_, ?_, ?_⟩ <;> intro hk <;> subst hk
  · simp only [ite_true]; rw [← t2]; split <;> simp_all
  · simp only [show (0 : Word) ≠ 2 by decide, show (0 : Word) ≠ 3 by decide, ite_false, ite_true]
    rw [← t0]; split <;> simp_all
  · simp only [show (1 : Word) ≠ 2 by decide, show (1 : Word) ≠ 3 by decide,
      show (1 : Word) ≠ 0 by decide, ite_false]
    rw [← t1]; split <;> simp_all

/-- `spellSlowN`'s answer on a decoded text at kind `3`: con-leche's `hexValue?`. -/
theorem spellSlow_T3 (b : Array UInt8) (i : Word) (s : String) (e : Word)
    (hd : decN b (i + 1).toNat (e - 1).toNat = .ok s) (h0 : e ≠ 0) (hb : ¬ 18446744073709551613 ≤ e)
    (hse : L.Scan.Str.scanStringN b i = e) :
    L.Scan.Values.spellSlowN b i 3 ≠ L.Scan.badHexW ↔ (hexValue? s).isSome := by
  have hne : e ≠ L.Scan.badHexW := fun h => hb (h ▸ by decide)
  have t3 : UInt64.ofNat (escHexN b (i + 1).toNat (e - 1).toNat) ≠ 0 ↔ (hexValue? s).isSome := by
    simp only [escHexN, hd, ofNat_ite_ne]
  unfold L.Scan.Values.spellSlowN
  rw [hse]
  simp only [h0, hb, ite_false, show (3 : Word) ≠ 2 by decide, ite_true]
  rw [← t3]; split <;> simp_all

variable (b : ByteArray) (h64 : System.Platform.numBits = 64) (hsize : b.size < 2 ^ 63)
include h64 hsize

theorem scanString_ok_word (i : USize) (s : String) (e : USize) (h : scanString b i = .ok s e) :
    L.Scan.Str.scanStringN b.data i.toUInt64 = e.toUInt64 ∧ e.toUInt64 ≠ 0 ∧
      ¬ 18446744073709551613 ≤ e.toUInt64 ∧
      decN b.data (i.toUInt64 + 1).toNat (e.toUInt64 - 1).toNat = .ok s := by
  have hw := StrLink.scanString_eq h64 b hsize i
  rw [h] at hw
  obtain ⟨h1, h2, h3⟩ := StrBody.scanString_body h64 b hsize i e s h
  have he : e.toUInt64.toNat = e.toNat := USize.toNat_toUInt64 e
  refine ⟨hw.symm, ?_, ?_, ?_⟩
  · intro h0; have := congrArg UInt64.toNat h0; rw [he] at this; simp at this; omega
  · rw [UInt64.le_iff_toNat_le, he]; simp; omega
  · have hi : (i.toUInt64 + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, USize.toNat_toUInt64]; simp; omega
    have he1 : (e.toUInt64 - 1).toNat = e.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, he]; simp; omega), he]; simp
    rw [hi, he1]; exact h3

theorem scanString_err_word (i : USize) (er : ScanErr) (h : scanString b i = .err er) :
    L.Scan.Str.scanStringN b.data i.toUInt64 = 0 ∨
      18446744073709551613 ≤ L.Scan.Str.scanStringN b.data i.toUInt64 := by
  have hw := StrLink.scanString_eq h64 b hsize i
  rw [h] at hw
  rw [← hw]; simp only [resW]
  rcases errW_zero_or_bad er.what with h0 | h0
  · exact .inl h0
  · exact .inr h0

/-- con-leche's slow path after the in-place compare (`X`: `scanString`'s failure where it fails,
else the string's end exactly when `f` accepts its text, and `z` when it does not: `0`, or
`badHexW` for a byte array literal), against `spell_slow`'s model at kind `k`, as words that
carry a bad string's code (`resW`). -/
theorem spellSlow_link {α β : Type} (i : USize) (k z : Word) (f : String → Option α) (X : ScanRes β)
    (hT : ∀ s (e : Word), decN b.data (i.toUInt64 + 1).toNat (e - 1).toNat = .ok s → e ≠ 0 →
      ¬ 18446744073709551613 ≤ e → L.Scan.Str.scanStringN b.data i.toUInt64 = e →
      (L.Scan.Values.spellSlowN b.data i.toUInt64 k ≠ z ↔ (f s).isSome))
    (hV : L.Scan.Str.scanStringN b.data i.toUInt64 ≠ 0 →
      ¬ 18446744073709551613 ≤ L.Scan.Str.scanStringN b.data i.toUInt64 →
      L.Scan.Values.spellSlowN b.data i.toUInt64 k = z ∨
      L.Scan.Values.spellSlowN b.data i.toUInt64 k = L.Scan.Str.scanStringN b.data i.toUInt64)
    (hX1 : ∀ er, scanString b i = .err er → resW X = errW er.what)
    (hX2 : ∀ s e, scanString b i = .ok s e → resW X = if (f s).isSome then e.toUInt64 else z) :
    resW X = L.Scan.Values.spellSlowN b.data i.toUInt64 k := by
  cases hs : scanString b i with
  | err er =>
    rw [hX1 er hs]
    have hw := StrLink.scanString_eq h64 b hsize i
    rw [hs] at hw
    simp only [resW] at hw
    rcases errW_zero_or_bad er.what with h0 | h0
    · rw [h0] at hw ⊢
      simp [L.Scan.Values.spellSlowN, ← hw]
    · rw [hw] at h0 ⊢
      have hne : L.Scan.Str.scanStringN b.data i.toUInt64 ≠ 0 := fun hz => by
        rw [hz] at h0; exact L.Scan.isBad_zero h0
      have hge : 18446744073709551613 ≤ L.Scan.Str.scanStringN b.data i.toUInt64 := h0
      unfold L.Scan.Values.spellSlowN
      rw [ite_eq_right hne, ite_eq_left hge]
  | ok s e =>
    obtain ⟨h1, h2, h3, h4⟩ := scanString_ok_word b h64 hsize i s e hs
    have hT := hT s e.toUInt64 h4 h2 h3 h1
    rw [hX2 s e hs]
    by_cases hf : (f s).isSome = true
    · rw [ite_eq_left hf]
      have := hT.mpr hf
      rcases hV (by rw [h1]; exact h2) (by rw [h1]; exact h3) with hV | hV
      · exact absurd hV this
      · rw [hV, h1]
    · rw [ite_eq_right hf]
      rcases hV (by rw [h1]; exact h2) (by rw [h1]; exact h3) with hV | hV
      · exact hV.symm
      · exact (Classical.byContradiction fun hn => hf (hT.mp (fun h0 => hn h0.symm)))

end slow

/-! ## `key_end`'s bound, needed for `key_at`'s precondition inside `scan_hints` -/

/-- A nonzero `strClose` is a closing quote at or past `j`, inside the array. -/
theorem strClose_ne_zero (b : ByteArray) (j : USize) (hne : strClose b j ≠ 0) :
    j ≤ strClose b j ∧ strClose b j < b.usize := by
  fun_induction strClose b j with
  | case1 j h c hc => exact ⟨USize.le_refl _, h⟩
  | case2 j h c hc hb h2 hd => exact absurd rfl hne
  | case3 j h c hc hb h2 hd ih =>
    obtain ⟨h1, h3⟩ := ih hne
    have hs1 := usizeStep b j h
    have hs2 := usizeStep b (j + 1) h2
    refine ⟨?_, h3⟩
    rw [USize.le_iff_toNat_le] at h1 ⊢
    omega
  | case4 j h c hc hb h2 => exact absurd rfl hne
  | case5 j h c hc hb hcc => exact absurd rfl hne
  | case6 j h c hc hb hcc ih =>
    obtain ⟨h1, h3⟩ := ih hne
    have hs1 := usizeStep b j h
    refine ⟨?_, h3⟩
    rw [USize.le_iff_toNat_le] at h1 ⊢
    omega
  | case7 j h => exact absurd rfl hne

/-- A nonzero `keyEnd` is the position of the key's closing quote, inside the array, at or past
`j`. -/
theorem keyEnd_ne_zero (b : ByteArray) (j : USize) (hne : keyEnd b j ≠ 0) :
    j ≤ keyEnd b j ∧ keyEnd b j < b.usize := by
  fun_induction keyEnd b j with
  | case1 j h c hc => exact ⟨USize.le_refl _, h⟩
  | case2 j h c hc hb => exact strClose_ne_zero b j hne
  | case3 j h c hc hb hcc => exact absurd rfl hne
  | case4 j h c hc hb hcc ih =>
    obtain ⟨h1, h3⟩ := ih hne
    have hstep := usizeStep b j h
    refine ⟨?_, h3⟩
    rw [USize.le_iff_toNat_le] at h1 ⊢
    omega
  | case5 j h => exact absurd rfl hne

theorem keyEnd_ne_zero_lt (b : ByteArray) (j : USize) (hne : keyEnd b j ≠ 0) :
    keyEnd b j < b.usize := (keyEnd_ne_zero b j hne).2

theorem keyEnd_ne_zero_ge (b : ByteArray) (j : USize) (hne : keyEnd b j ≠ 0) :
    j ≤ keyEnd b j := (keyEnd_ne_zero b j hne).1

/-- `Key.ctorIdx`, as a word, picks out `.kRegular` (`57`, `scan_hints`' only recognised key). -/
theorem key_ctorIdx_word_eq_regular_iff (k : Key) : UInt64.ofNat k.ctorIdx = 57 ↔ k = Key.kRegular := by
  cases k <;> decide

variable (b : ByteArray) (h64 : System.Platform.numBits = 64) (hsize : b.size < 2 ^ 63)

include h64 hsize in
/-- The bridge every byte compare in this file goes through: at a position `pos` whose word form
is `wpos` (equal `.toNat`), con-leche's `byteAt` agrees with a byte literal iff the model's
`byteW` does with its word form *and* `wpos` is in bounds — the bound is actually automatic either
way (`byteAt`/`byteW` both read `0` past the end, and no literal here is `0`), stated because
every model condition carries it. -/
theorem byteAt_lt_iff (pos : USize) (wpos : Word) (lit : Nat) (hlit0 : 0 < lit) (hlit256 : lit < 256)
    (heq : pos.toNat = wpos.toNat) :
    byteAt b pos = (OfNat.ofNat lit : UInt8) ↔
      (wpos < UInt64.ofNat b.data.size ∧ byteW b.data wpos = (OfNat.ofNat lit : Word)) := by
  have hsize64 : b.size < 2 ^ 64 := by omega
  constructor
  · intro h
    refine ⟨?_, (byteAt_pos_iff b h64 hsize64 pos wpos lit hlit256 heq).mp h⟩
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' (show b.data.size < 2 ^ 64 by
      have : b.data.size = b.size := rfl; omega)]
    by_cases hb : wpos.toNat < b.data.size
    · exact hb
    · exfalso
      rw [byteAt_eq_getD b h64 hsize64, heq] at h
      rw [Array.getD, dite_eq_right hb] at h
      have := congrArg UInt8.toNat h
      simp only [UInt8.toNat_ofNat] at this
      omega
  · intro ⟨_, h⟩
    exact (byteAt_pos_iff b h64 hsize64 pos wpos lit hlit256 heq).mpr h

/-! ## `slot_nat` -/

/-! ## `scan_quoted_nat` -/

include h64 hsize in
/-- `scan_quoted_nat(i)`, through the model: `"digits"`. -/
@[refines_part ConLeche.Frontend.scanQuotedNat "validity"]
theorem scanQuotedNat_eq_quotedNatN (i : USize) :
    resW (scanQuotedNat b i) = quotedNatN b.data i.toUInt64 := by
  have hsize64 : b.size < 2 ^ 64 := by omega
  have hcond : byteAt b i = 34 ↔ (i.toUInt64 < UInt64.ofNat b.data.size ∧ byteW b.data i.toUInt64 = 34) :=
    byteAt_lt_iff b h64 hsize i i.toUInt64 34 (by decide) (by decide) (by rw [USize.toNat_toUInt64])
  have hskip_eq : (skipDigits b (i + 1)).toUInt64 =
      UInt64.ofNat (skipDigitsN b.data (i.toUInt64 + 1).toNat) := by
    have hi1 : (i + 1).toNat = (i.toUInt64 + 1).toNat := by
      simp only [USize.toNat_add, UInt64.toNat_add, USize.toNat_ofNat, UInt64.toNat_ofNat,
        USize.toNat_toUInt64, h64] <;> omega
    rw [skipDigits_toUInt64_eq b h64 hsize64, hi1]
  have heqcond : skipDigits b (i + 1) = i + 1 ↔
      UInt64.ofNat (skipDigitsN b.data (i.toUInt64 + 1).toNat) = i.toUInt64 + 1 := by
    have hi1' : (i + 1).toUInt64 = i.toUInt64 + 1 := by rw [add_toUInt64 h64, ofNat_toUInt64 h64]
    rw [← hskip_eq, ← hi1', eq_toUInt64_iff]
  have hcond2 : byteAt b (skipDigits b (i + 1)) = 34 ↔
      (UInt64.ofNat (skipDigitsN b.data (i.toUInt64 + 1).toNat) < UInt64.ofNat b.data.size ∧
        byteW b.data (UInt64.ofNat (skipDigitsN b.data (i.toUInt64 + 1).toNat)) = 34) := by
    rw [← hskip_eq]
    exact byteAt_lt_iff b h64 hsize (skipDigits b (i + 1)) (skipDigits b (i + 1)).toUInt64 34
      (by decide) (by decide) (by rw [USize.toNat_toUInt64])
  have hlast : (skipDigits b (i + 1) + 1).toUInt64 =
      UInt64.ofNat (skipDigitsN b.data (i.toUInt64 + 1).toNat) + 1 := by
    rw [add_toUInt64 h64, hskip_eq, ofNat_toUInt64 h64]
  unfold scanQuotedNat quotedNatN
  dsimp only
  by_cases h1 : byteAt b i = 34
  · obtain ⟨h1A, h1B⟩ := hcond.mp h1
    have h1b : ¬ (byteAt b i != 34) = true := by simpa using h1
    rw [ite_eq_right h1b,
      ite_eq_left (⟨h1A, h1B⟩ : i.toUInt64 < UInt64.ofNat b.data.size ∧ byteW b.data i.toUInt64 = 34)]
    by_cases hf : skipDigits b (i + 1) ≠ i + 1 ∧ byteAt b (skipDigits b (i + 1)) = 34
    · have hfb : (skipDigits b (i + 1) != i + 1 && byteAt b (skipDigits b (i + 1)) == 34) = true := by
        simpa using hf
      rw [ite_eq_left hfb, ite_eq_left ⟨fun hx => hf.1 (heqcond.mpr hx), (hcond2.mp hf.2).1,
        (hcond2.mp hf.2).2⟩]
      simp [resW, hlast]
    · have hfb : ¬ (skipDigits b (i + 1) != i + 1 && byteAt b (skipDigits b (i + 1)) == 34) = true := by
        simpa using hf
      rw [ite_eq_right hfb, ite_eq_right (fun ⟨hx1, hx2, hx3⟩ =>
        hf ⟨fun h => hx1 (heqcond.mp h), hcond2.mpr ⟨hx2, hx3⟩⟩)]
      refine spellSlow_link b h64 hsize i 2 0 decimalValue? _
        (fun s e hd h0 hb hse => (spellSlow_T _ _ _ s e hd h0 hb hse).1 rfl)
        (spellSlowN_cases _ _ _ (by decide))
        (fun er h => by simp [h, resW]) (fun s e h => by simp only [h]; split <;> simp_all [resW, errW])
  · have h1b : (byteAt b i != 34) = true := by simpa using h1
    rw [ite_eq_left h1b, ite_eq_right (fun hx => h1 (hcond.mpr hx))]
    rfl

include h64 hsize in
/-- con-leche's `scanQuotedHex` (task 656) is `spell_slow(i, 3)`: the string decoded, then
`hexValue?`; a string that is no `String` answers its code. -/
@[refines_part ConLeche.Frontend.scanQuotedHex "validity"]
theorem scanQuotedHex_eq_spellSlowN (i : USize) :
    resW (scanQuotedHex b i) = L.Scan.Values.spellSlowN b.data i.toUInt64 3 :=
  spellSlow_link b h64 hsize i 3 L.Scan.badHexW hexValue? _
    (fun s e hd h0 hb hse => spellSlow_T3 _ _ s e hd h0 hb hse) (spellSlowN_cases3 _ _)
    (fun er h => by simp [scanQuotedHex, h, resW])
    (fun s e h => by
      simp only [scanQuotedHex, h]
      split <;> simp_all [resW, errW])

/-! ## `scan_binder_info` -/

include h64 hsize in
/-- `scan_binder_info(i)`, through the model: the four `binderInfo` spellings. -/
theorem scanBinderInfo_eq_binderInfoN (i : USize) :
    resW (scanBinderInfo b i) = binderInfoN b.data i.toUInt64 := by
  have hsizeU : b.size < USize.size := by rw [USize.size_eq_two_pow, h64]; omega
  have hcond := byteAt_lt_iff b h64 hsize i i.toUInt64 34 (by decide) (by decide)
    (by rw [USize.toNat_toUInt64])
  have hi1 : (i + 1).toNat = (i.toUInt64 + 1).toNat := by
    simp only [USize.toNat_add, UInt64.toNat_add, USize.toNat_ofNat, UInt64.toNat_ofNat,
      USize.toNat_toUInt64, h64] <;> omega
  unfold scanBinderInfo binderInfoN
  rw [matchLit_eq_N_words b (i + 1) hsizeU "default\"" 0 8 lit_default (by decide)
        (size_toUTF8_lt "default\"" 8 rfl (by decide)),
      matchLit_eq_N_words b (i + 1) hsizeU "implicit\"" 8 9 lit_implicit (by decide)
        (size_toUTF8_lt "implicit\"" 9 rfl (by decide)),
      matchLit_eq_N_words b (i + 1) hsizeU "strictImplicit\"" 17 15 lit_strictImplicit (by decide)
        (size_toUTF8_lt "strictImplicit\"" 15 rfl (by decide)),
      matchLit_eq_N_words b (i + 1) hsizeU "instImplicit\"" 32 13 lit_instImplicit (by decide)
        (size_toUTF8_lt "instImplicit\"" 13 rfl (by decide)),
      hi1]
  have hk : ∀ k : USize, (i + k).toUInt64 = i.toUInt64 + k.toUInt64 := fun k => add_toUInt64 h64 i k
  by_cases h1 : byteAt b i = 34
  · obtain ⟨h1A, h1B⟩ := hcond.mp h1
    have h1b' : ¬ (byteAt b i != 34) = true := by simpa using h1
    rw [ite_eq_right h1b', ite_eq_left (⟨h1A, h1B⟩ : i.toUInt64 < UInt64.ofNat b.data.size ∧ byteW b.data i.toUInt64 = 34)]
    by_cases h2 : matchLitN b.data (i.toUInt64 + 1).toNat WORDS 0 8 0
    · simp only [h2, ite_true, resW, hk, ofNat_toUInt64 h64]
    · simp only [h2, Bool.false_eq_true, ite_false]
      by_cases h3 : matchLitN b.data (i.toUInt64 + 1).toNat WORDS 8 9 0
      · simp only [h3, ite_true, resW, hk, ofNat_toUInt64 h64]
      · simp only [h3, Bool.false_eq_true, ite_false]
        by_cases h4 : matchLitN b.data (i.toUInt64 + 1).toNat WORDS 17 15 0
        · simp only [h4, ite_true, resW, hk, ofNat_toUInt64 h64]
        · simp only [h4, Bool.false_eq_true, ite_false]
          by_cases h5 : matchLitN b.data (i.toUInt64 + 1).toNat WORDS 32 13 0
          · simp only [h5, ite_true, resW, hk, ofNat_toUInt64 h64]
          · simp only [h5, Bool.false_eq_true, ite_false]
            refine spellSlow_link b h64 hsize i 0 0 BinderInfoRec.ofString? _
              (fun s e hd h0 hb hse => (spellSlow_T _ _ _ s e hd h0 hb hse).2.1 rfl)
              (spellSlowN_cases _ _ _ (by decide))
              (fun er h => by simp [h, resW]) (fun s e h => by simp only [h]; split <;> simp_all [resW, errW])
  · have h1b' : (byteAt b i != 34) = true := by simpa using h1
    rw [ite_eq_left h1b', ite_eq_right (fun hx => h1 (hcond.mpr hx))]
    rfl

/-! ## `key_of_member` -/

include h64 hsize in
/-- `key_of_member(i, ke)`, through the model: in place, else decoded and looked up. -/
theorem keyOfMember_eq (p ke : USize) (hp : p.toNat + 1 ≤ ke.toNat) (hke : ke.toNat < b.size) :
    UInt64.ofNat (keyOfMember b p ke).ctorIdx =
      L.Scan.Values.keyOfMemberN b.data p.toUInt64 ke.toUInt64 := by
  have hpU : p < b.usize := by
    rw [USize.lt_iff_toNat_lt, usize_toNat_eq b h64 (by omega)]; omega
  have hp1 : (p + 1).toNat = p.toNat + 1 := usizeStep b p hpU
  have hge : p + 1 ≤ ke := by rw [USize.le_iff_toNat_le, hp1]; exact hp
  have hi' : p.toNat + 1 + (ke - (p + 1)).toNat < b.size := by
    rw [USize.toNat_sub_of_le _ _ hge, hp1]; omega
  have hkl : (ke - (p + 1)).toUInt64 = ke.toUInt64 - (p.toUInt64 + 1) := by
    rw [sub_toUInt64 h64, add_toUInt64 h64, ofNat_toUInt64 h64]
  have hk := keyAt_eq_keyAtN b h64 hsize p (ke - (p + 1)) hi'
  rw [hkl] at hk
  unfold keyOfMember L.Scan.Values.keyOfMemberN
  dsimp only
  by_cases hu : keyAt b p (ke - (p + 1)) = .kUnknown
  · have hk0 : keyAtN b.data p.toUInt64 (ke.toUInt64 - (p.toUInt64 + 1)) = 0 := by
      rw [← hk, hu]; rfl
    rw [hu, ite_eq_left hk0]
    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
    unfold L.Scan.Esc.keySlowN L.Scan.Esc.decN
    rw [USize.toNat_toUInt64, USize.toNat_toUInt64, hp1]
    cases unescapeGo (b.extract (p.toNat + 1) ke.toNat) 0 "" <;> rfl
  · have hne : (keyAt b p (ke - (p + 1)) != .kUnknown) = true := by simpa using hu
    have hk0 : ¬ keyAtN b.data p.toUInt64 (ke.toUInt64 - (p.toUInt64 + 1)) = 0 := by
      intro h0
      have h1 := hk.trans h0
      revert h1 hu
      generalize keyAt b p (ke - (p + 1)) = k
      cases k <;> decide
    rw [ite_eq_left hne, ite_eq_right hk0, hk]

/-! ## `scan_hints` -/

include h64 hsize in
/-- `scan_hints(i)`, through the model: validating only (the recovered `natVal`/the spelling
itself are dropped, as the model does). -/
theorem scanHints_eq_hintsN (i : USize) :
    resW (scanHints b i) = hintsN b.data i.toUInt64 := by
  have hsize64 : b.size < 2 ^ 64 := by omega
  have hsizeU : b.size < USize.size := by rw [USize.size_eq_two_pow, h64]; omega
  have hcond34 := byteAt_lt_iff b h64 hsize i i.toUInt64 34 (by decide) (by decide)
    (by rw [USize.toNat_toUInt64])
  have hcond123 := byteAt_lt_iff b h64 hsize i i.toUInt64 123 (by decide) (by decide)
    (by rw [USize.toNat_toUInt64])
  unfold scanHints hintsN
  simp only [resW, errW]
  have hi1 : (i + 1).toNat = (i.toUInt64 + 1).toNat := by
    simp only [USize.toNat_add, UInt64.toNat_add, USize.toNat_ofNat, UInt64.toNat_ofNat,
      USize.toNat_toUInt64, h64] <;> omega
  rw [matchLit_eq_N_words b (i + 1) hsizeU "abbrev\"" 45 7 lit_abbrev (by decide)
        (size_toUTF8_lt "abbrev\"" 7 rfl (by decide)),
      matchLit_eq_N_words b (i + 1) hsizeU "opaque\"" 52 7 lit_opaque (by decide)
        (size_toUTF8_lt "opaque\"" 7 rfl (by decide)),
      hi1]
  by_cases h1 : byteAt b i = 34
  · have h1' : (byteAt b i == 34) = true := by simpa using h1
    rw [ite_eq_left h1', ite_eq_left (hcond34.mp h1)]
    by_cases h2 : matchLitN b.data (i.toUInt64 + 1).toNat WORDS 45 7 0
    · simp only [h2, ite_true]
      rw [add_toUInt64 h64, ofNat_toUInt64 h64]
    · simp only [h2, Bool.false_eq_true, ite_false]
      by_cases h3 : matchLitN b.data (i.toUInt64 + 1).toNat WORDS 52 7 0
      · simp only [h3, ite_true]
        rw [add_toUInt64 h64, ofNat_toUInt64 h64]
      · simp only [h3, Bool.false_eq_true, ite_false]
        exact spellSlow_link b h64 hsize i 1 0 HintsRec.ofString? _
          (fun s e hd h0 hb hse => (spellSlow_T _ _ _ s e hd h0 hb hse).2.2 rfl)
          (spellSlowN_cases _ _ _ (by decide))
          (fun er h => by simp [h, resW]) (fun s e h => by simp only [h]; split <;> simp_all [resW, errW])
  · have h1' : ¬ (byteAt b i == 34) = true := by simpa using h1
    rw [ite_eq_right h1', ite_eq_right (fun hx => h1 (hcond34.mpr hx))]
    by_cases h4 : byteAt b i = 123
    · have h4' : (byteAt b i == 123) = true := by simpa using h4
      rw [ite_eq_left h4', ite_eq_left (hcond123.mp h4)]
      have hp_eq : (skipWs b (i + 1)).toUInt64 =
          UInt64.ofNat (skipWsN b.data (i.toUInt64 + 1).toNat) := by
        rw [skipWs_toUInt64_eq b h64 hsize64, hi1]
      rw [← hp_eq]
      unfold hintsObjN
      generalize hp_def : skipWs b (i + 1) = p
      have hcondP := byteAt_lt_iff b h64 hsize p p.toUInt64 34 (by decide) (by decide)
        (by rw [USize.toNat_toUInt64])
      by_cases h5 : byteAt b p = 34
      · have h5' : ¬ (byteAt b p != 34) = true := by simpa using h5
        obtain ⟨h5A, h5B⟩ := hcondP.mp h5
        rw [ite_eq_right h5', ite_eq_right (show ¬ ¬ (p.toUInt64 < UInt64.ofNat b.data.size ∧
          byteW b.data p.toUInt64 = 34) from fun hx => hx ⟨h5A, h5B⟩)]
        have hp1 : (p + 1).toNat = (p.toUInt64 + 1).toNat := by
          simp only [USize.toNat_add, UInt64.toNat_add, USize.toNat_ofNat, UInt64.toNat_ofNat,
            USize.toNat_toUInt64, h64] <;> omega
        have hke_eq : (keyEnd b (p + 1)).toUInt64 =
            UInt64.ofNat (keyEndN b.data (p.toUInt64 + 1).toNat) := by
          rw [keyEnd_toUInt64_eq b h64 hsize64, hp1]
        have hp_lt : p < b.usize := by
          rw [USize.lt_iff_toNat_lt, usize_toNat_eq b h64 hsize64]
          rw [UInt64.lt_iff_toNat_lt, USize.toNat_toUInt64] at h5A
          have : (UInt64.ofNat b.data.size).toNat = b.data.size := UInt64.toNat_ofNat_of_lt' hsize64
          have hbd : b.data.size = b.size := rfl
          omega
        have hpstep : (p + 1).toNat = p.toNat + 1 := usizeStep b p hp_lt
        by_cases h6 : keyEnd b (p + 1) = 0
        · have h6' : UInt64.ofNat (keyEndN b.data (p.toUInt64 + 1).toNat) = 0 := by
            rw [← hke_eq, h6]; rfl
          have h6b : (keyEnd b (p + 1) == 0) = true := by simpa using h6
          rw [ite_eq_left h6b, ite_eq_left h6']
        · have h6' : ¬ UInt64.ofNat (keyEndN b.data (p.toUInt64 + 1).toNat) = 0 := by
            rw [← hke_eq]
            exact fun hx => h6 ((eq_toUInt64_iff _ _).mpr (by rw [hx]; rfl))
          have h6b : ¬ (keyEnd b (p + 1) == 0) = true := by simpa using h6
          rw [ite_eq_right h6b, ite_eq_right h6']
          have hge := keyEnd_ne_zero_ge b (p + 1) h6
          have hlt := keyEnd_ne_zero_lt b (p + 1) h6
          rw [USize.le_iff_toNat_le] at hge
          rw [USize.lt_iff_toNat_lt, usize_toNat_eq b h64 hsize64] at hlt
          have hi' : p.toNat + 1 + (keyEnd b (p + 1) - (p + 1)).toNat < b.size := by
            rw [USize.toNat_sub_of_le _ _ hge]
            omega
          have hkeyAt := keyOfMember_eq b h64 hsize p (keyEnd b (p + 1)) (by omega) hlt
          rw [hke_eq] at hkeyAt
          by_cases h7 : keyOfMember b p (keyEnd b (p + 1)) = Key.kRegular
          · have h7' : L.Scan.Values.keyOfMemberN b.data p.toUInt64
                (UInt64.ofNat (keyEndN b.data (p.toUInt64 + 1).toNat)) = 57 := by
              rw [← hkeyAt, h7]; rfl
            rw [ite_eq_right (show ¬ L.Scan.Values.keyOfMemberN b.data p.toUInt64
                (UInt64.ofNat (keyEndN b.data (p.toUInt64 + 1).toNat)) ≠ 57
              from fun hx => hx h7')]
            simp only [h7]
            have hv_eq := valueAt_eq_valueAtN b h64 hsize p (keyEnd b (p + 1))
            rw [hke_eq] at hv_eq
            by_cases h8 : valueAt b p (keyEnd b (p + 1)) = p
            · have h8' : valueAtN b.data p.toUInt64 (UInt64.ofNat (keyEndN b.data (p.toUInt64 + 1).toNat)) =
                  p.toUInt64 := by
                rw [← hv_eq, h8]
              have h8b : (valueAt b p (keyEnd b (p + 1)) == p) = true := by simpa using h8
              rw [h8b]
              simp only [h8', ite_true]
            · have h8' : ¬ valueAtN b.data p.toUInt64
                  (UInt64.ofNat (keyEndN b.data (p.toUInt64 + 1).toNat)) = p.toUInt64 := by
                rw [← hv_eq]
                intro hx; exact h8 ((eq_toUInt64_iff _ _).mpr hx)
              have h8b : (valueAt b p (keyEnd b (p + 1)) == p) = false := by simpa using h8
              rw [h8b]
              simp only [h8', ite_false]
              unfold hintsNumN
              have he_eq : (numEnd b (valueAt b p (keyEnd b (p + 1)))).toUInt64 =
                  UInt64.ofNat (numEndN b.data
                    (valueAt b p (keyEnd b (p + 1))).toUInt64.toNat) :=
                numEnd_toUInt64_eq b h64 hsize64 _
              rw [hv_eq] at he_eq
              by_cases h9 : numEnd b (valueAt b p (keyEnd b (p + 1))) = valueAt b p (keyEnd b (p + 1))
              · have h9' : UInt64.ofNat (numEndN b.data
                    (valueAtN b.data p.toUInt64 (UInt64.ofNat (keyEndN b.data (p.toUInt64 + 1).toNat))).toNat) =
                    valueAtN b.data p.toUInt64 (UInt64.ofNat (keyEndN b.data (p.toUInt64 + 1).toNat)) := by
                  rw [← he_eq, ← hv_eq, h9]
                have h9b : (numEnd b (valueAt b p (keyEnd b (p + 1))) ==
                    valueAt b p (keyEnd b (p + 1))) = true := by simpa using h9
                rw [h9b]
                simp only [h9', ite_true]
                rfl
              · have h9' : ¬ UInt64.ofNat (numEndN b.data
                    (valueAtN b.data p.toUInt64 (UInt64.ofNat (keyEndN b.data (p.toUInt64 + 1).toNat))).toNat) =
                    valueAtN b.data p.toUInt64 (UInt64.ofNat (keyEndN b.data (p.toUInt64 + 1).toNat)) := by
                  rw [← he_eq, ← hv_eq]
                  intro hx; exact h9 ((eq_toUInt64_iff _ _).mpr hx)
                have h9b : (numEnd b (valueAt b p (keyEnd b (p + 1))) ==
                    valueAt b p (keyEnd b (p + 1))) = false := by simpa using h9
                rw [h9b]
                simp only [h9', ite_false]
                have hq_eq : (skipWs b (numEnd b (valueAt b p (keyEnd b (p + 1))))).toUInt64 =
                    UInt64.ofNat (skipWsN b.data
                      (numEnd b (valueAt b p (keyEnd b (p + 1)))).toUInt64.toNat) :=
                  skipWs_toUInt64_eq b h64 hsize64 _
                rw [he_eq] at hq_eq
                have hcondQ := byteAt_lt_iff b h64 hsize
                  (skipWs b (numEnd b (valueAt b p (keyEnd b (p + 1)))))
                  (skipWs b (numEnd b (valueAt b p (keyEnd b (p + 1))))).toUInt64 125
                  (by decide) (by decide) (by rw [USize.toNat_toUInt64])
                by_cases h10 : byteAt b (skipWs b (numEnd b (valueAt b p (keyEnd b (p + 1))))) = 125
                · have h10' := hcondQ.mp h10
                  have h10b : (byteAt b (skipWs b (numEnd b (valueAt b p (keyEnd b (p + 1))))) == 125)
                      = true := by simpa using h10
                  rw [hq_eq] at h10'
                  rw [ite_eq_left h10b, ite_eq_left h10']
                  show (skipWs b (numEnd b (valueAt b p (keyEnd b (p + 1)))) + 1).toUInt64 = _
                  rw [add_toUInt64 h64, hq_eq, ofNat_toUInt64 h64]
                · have h10' : ¬ ((skipWs b (numEnd b (valueAt b p (keyEnd b (p + 1))))).toUInt64 <
                      UInt64.ofNat b.data.size ∧
                      byteW b.data (skipWs b (numEnd b (valueAt b p (keyEnd b (p + 1))))).toUInt64 = 125) :=
                    fun hx => h10 (hcondQ.mpr hx)
                  rw [hq_eq] at h10'
                  have h10b : ¬ (byteAt b (skipWs b (numEnd b (valueAt b p (keyEnd b (p + 1))))) == 125)
                      = true := by simpa using h10
                  rw [ite_eq_right h10b, ite_eq_right h10']
                  rfl
          · have h7' : ¬ L.Scan.Values.keyOfMemberN b.data p.toUInt64
                (UInt64.ofNat (keyEndN b.data (p.toUInt64 + 1).toNat)) = 57 := by
              rw [← hkeyAt]
              exact fun hx => h7 ((key_ctorIdx_word_eq_regular_iff _).mp hx)
            rw [ite_eq_left (show L.Scan.Values.keyOfMemberN b.data p.toUInt64
                (UInt64.ofNat (keyEndN b.data (p.toUInt64 + 1).toNat)) ≠ 57
              from h7')]
            cases hkc : keyOfMember b p (keyEnd b (p + 1)) <;> simp_all
      · have h5' : (byteAt b p != 34) = true := by simpa using h5
        have h5'' : ¬ (p.toUInt64 < UInt64.ofNat b.data.size ∧ byteW b.data p.toUInt64 = 34) :=
          fun hx => h5 (hcondP.mpr hx)
        rw [ite_eq_left h5', ite_eq_left h5'']
    · have h4' : ¬ (byteAt b i == 123) = true := by simpa using h4
      rw [ite_eq_right h4', ite_eq_right (fun hx => h4 (hcond123.mpr hx))]

end ConAgua.Scan
