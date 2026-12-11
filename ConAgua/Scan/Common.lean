module

public import ConAgua.L.Semantics
import ConAgua.L.GrindAttr
public import ConAgua.L.LocNF
@[expose] public section

/-!
# Shared facts for the Stage B validator (`ConAgua/Scan/{Str,Values,Member,Records,Line}.lean`)

The validator's models compute with words, as the L code does: a position is a `Word`, compared
with `UInt64.ofNat b.size` (what `len(IN.u8)` evaluates to), and a validator returns the
position after what it read, `0` for failure (no success position is `0`).
-/

namespace L.Scan

/-- A word below `UInt64.ofNat n` is below `n`: a position the L code has compared with
`len(IN.u8)` is inside the array. -/
theorem lt_of_lt_ofNat {j : Word} {n : Nat} (h : j < UInt64.ofNat n) : j.toNat < n := by
  rw [UInt64.lt_iff_toNat_lt] at h
  have := UInt64.toNat_ofNat_le (n := n)
  omega

/-- Stepping a position below `UInt64.ofNat n` does not wrap. -/
theorem toNat_add_one_of_lt_ofNat {j : Word} {n : Nat} (h : j < UInt64.ofNat n) :
    (j + 1).toNat = j.toNat + 1 := by
  rw [UInt64.lt_iff_toNat_lt] at h
  have := (UInt64.ofNat n).toNat_lt
  rw [UInt64.toNat_add]; simp; omega

attribute [lang_grind =] L.St.setLocs_mem

/-! ## A string that is no `String`

A scanner that reads a string (`scan_string`, and the records and the line that contain one)
fails with one of two codes instead of `0` when the string is not Unicode text, as con-leche's
scanner fails with the tag `badUtf8` or `badSurrogate` (and `ScanErr.toError` makes such a
failure a reject): `badUtf8W` for bytes that are not UTF-8, `badSurW` for a `\u` escape of a
surrogate without its pair. A `byteArrayVal` literal that is not pairs of lowercase hexadecimal
digits fails with a third code, `badHexW` (con-leche's tag `badByteArrayVal`, also a reject since
con-leche task #667). All three are above every position (an input is shorter than `2 ^ 63`
bytes). -/

/-- The failure code of a string whose bytes are not UTF-8. -/
def badUtf8W : Word := 0xFFFFFFFFFFFFFFFF
/-- The failure code of a string that escapes a surrogate without its pair. -/
def badSurW : Word := 0xFFFFFFFFFFFFFFFE

/-- The failure code of a `byteArrayVal` literal that is not pairs of lowercase hexadecimal
digits. -/
def badHexW : Word := 0xFFFFFFFFFFFFFFFD

/-- `w` is one of the three codes. -/
def IsBad (w : Word) : Prop := badHexW ≤ w

instance (w : Word) : Decidable (IsBad w) := inferInstanceAs (Decidable (badHexW ≤ w))

theorem isBad_iff (w : Word) : IsBad w ↔ w = badUtf8W ∨ w = badSurW ∨ w = badHexW := by
  unfold IsBad badSurW badUtf8W badHexW
  constructor
  · intro h
    have h1 := UInt64.le_iff_toNat_le.mp h
    have h2 := w.toNat_lt
    simp only [UInt64.reduceToNat] at h1
    rcases (show w.toNat = 18446744073709551613 ∨ w.toNat = 18446744073709551614 ∨
        w.toNat = 18446744073709551615 by omega) with h | h | h
    · exact .inr (.inr (UInt64.toNat_inj.mp (by rw [h]; rfl)))
    · exact .inr (.inl (UInt64.toNat_inj.mp (by rw [h]; rfl)))
    · exact .inl (UInt64.toNat_inj.mp (by rw [h]; rfl))
  · rintro (rfl | rfl | rfl) <;> decide

/-- A word below `2 ^ 63` is no code. -/
theorem not_isBad_of_lt {w : Word} (h : w.toNat < 2 ^ 63) : ¬ IsBad w := by
  unfold IsBad badHexW; rw [UInt64.le_iff_toNat_le]; simp only [UInt64.reduceToNat]; omega

theorem isBad_zero : ¬ IsBad 0 := by decide
theorem isBad_one : ¬ IsBad 1 := by decide

end L.Scan
