module

public import ConAgua.L.Examples
public import ConLeche.Frontend.Scan.Scanner
import ConAgua.Census.Attr
import ConLeche.Verify.Scan.Proof.Scalars
@[expose] public section

/-!
# Linking the Nat-position models to con-leche's `USize`-position originals

`L.Examples.strCloseN` is con-leche's `ConLeche.Frontend.strClose` with `Nat` positions over
`Array UInt8` in place of `USize` positions over `ByteArray`. This file proves the two agree, so
that the `vcgen` spec against `strCloseN` (`L.Examples.strClose_spec`) composes into a spec
against the real con-leche function: `fun_induction` on `strClose`, whose cases line up with
`strCloseN`'s arms one for one.

`System.Platform.numBits = 64` (equivalently `USize.size = 2 ^ 64`) and `b.size < 2 ^ 64` are
needed only for the one place a `USize` position can run past the array without this: `ByteArray`
has no upper bound on `.size`, so `¬ i < b.usize` only gives `b.size ≤ i.toNat` once `b.usize.toNat`
is known to equal `b.size` outright, rather than `b.size % USize.size` (`usizeGe`). Every other
step (`usizeInBounds`, `usizeStep`, both imported from `ConLeche.Frontend.Scan.Scanner`) holds on any
platform: a position inside the array never overflows regardless of the word width.
-/

namespace ConAgua.Scan

open ConLeche.Frontend L.Examples

/-! ## The bounds kit, lifted to `Array UInt8`/`Nat` -/

theorem usizeInBounds' (b : ByteArray) (i : USize) (h : i < b.usize) : i.toNat < b.data.size :=
  usizeInBounds b i h

/-- `b.usize.toNat` is `b.size % USize.size`, which is `b.size` itself once `b.size < 2 ^ 64`
and `USize.size = 2 ^ 64` (the platform hypothesis, task's "Link" step). -/
theorem usize_toNat_eq (b : ByteArray) (h64 : System.Platform.numBits = 64)
    (hsize : b.size < 2 ^ 64) : b.usize.toNat = b.size := by
  simp only [ByteArray.usize, USize.toNat_ofNat']
  rw [h64]; omega

theorem usizeGe (b : ByteArray) (i : USize) (h64 : System.Platform.numBits = 64)
    (hsize : b.size < 2 ^ 64) (h : ¬ i < b.usize) : b.data.size ≤ i.toNat := by
  have h' : ¬ i.toNat < b.usize.toNat := fun hc => h (USize.lt_iff_toNat_lt.mpr hc)
  rw [usize_toNat_eq b h64 hsize] at h'
  have : b.data.size = b.size := rfl
  omega

/-- `b.uget i h` is `b.data[i.toNat]`, so a boolean comparison against it is a comparison of the
model's `Array UInt8` access. -/
theorem uget_eq (b : ByteArray) (i : USize) (h : i.toNat < b.data.size) :
    b.uget i (by simpa using h) = b.data[i.toNat]'h := rfl

theorem usize_size_eq64 (h64 : System.Platform.numBits = 64) : USize.size = 2 ^ 64 := by
  unfold USize.size; rw [h64]

/-! ## `str_close` -/

section strClose
variable (b : ByteArray) (h64 : System.Platform.numBits = 64) (hsize : b.size < 2 ^ 64)

include h64 hsize in
@[refines ConLeche.Frontend.strClose]
theorem strClose_toNat_eq (j : USize) :
    (strClose b j).toNat = strCloseN b.data j.toNat := by
  fun_induction strClose b j with
  | case1 j h c hc =>
    have hc' : b.data[j.toNat]'(usizeInBounds' b j h) = 34 := by
      have h2 : (b.uget j (usizeInBounds' b j h) == 34) = true := hc
      simpa [uget_eq] using h2
    rw [strCloseN_quote b.data j.toNat (usizeInBounds' b j h) hc']
  | case2 j h c hc hbEsc h2 hd =>
    have hbEsc' : b.data[j.toNat]'(usizeInBounds' b j h) = 92 := by
      have h2' : (b.uget j (usizeInBounds' b j h) == 92) = true := hbEsc
      simpa [uget_eq] using h2'
    have hstep := usizeStep b j h
    have hd' : b.data[(j + 1).toNat]'(usizeInBounds' b (j + 1) h2) < 32 := by
      have h2' : b.uget (j + 1) (usizeInBounds' b (j + 1) h2) < 32 := hd
      simpa [uget_eq] using h2'
    rw [show (0 : USize).toNat = 0 from rfl,
      strCloseN_esc_ctrl b.data j.toNat (j + 1).toNat hstep (usizeInBounds' b (j + 1) h2)
        hbEsc' hd']
  | case3 j h c hc hbEsc h2 hd ih =>
    have hbEsc' : b.data[j.toNat]'(usizeInBounds' b j h) = 92 := by
      have h2' : (b.uget j (usizeInBounds' b j h) == 92) = true := hbEsc
      simpa [uget_eq] using h2'
    have hstep := usizeStep b j h
    have hstep2 := usizeStep b (j + 1) h2
    have hd' : ¬ b.data[(j + 1).toNat]'(usizeInBounds' b (j + 1) h2) < 32 := by
      have h2' : ¬ b.uget (j + 1) (usizeInBounds' b (j + 1) h2) < 32 := hd
      simpa [uget_eq] using h2'
    have hkk : (j + 1 + 1).toNat = j.toNat + 2 := by omega
    rw [ih, hkk]
    exact (strCloseN_esc b.data j.toNat (j + 1).toNat (j.toNat + 2) hstep rfl
      (usizeInBounds' b (j + 1) h2) hbEsc' hd').symm
  | case4 j h c hc hbEsc h2 =>
    have hbEsc' : b.data[j.toNat]'(usizeInBounds' b j h) = 92 := by
      have h2' : (b.uget j (usizeInBounds' b j h) == 92) = true := hbEsc
      simpa [uget_eq] using h2'
    have hstep := usizeStep b j h
    have hend : b.data.size ≤ (j + 1).toNat := usizeGe b (j + 1) h64 hsize h2
    rw [show (0 : USize).toNat = 0 from rfl]
    exact (strCloseN_esc_end b.data j.toNat (usizeInBounds' b j h) hbEsc' (by omega)).symm
  | case5 j h c hc hbEsc hlt =>
    have hc' : b.data[j.toNat]'(usizeInBounds' b j h) ≠ 34 := by
      have h2' : ¬ (b.uget j (usizeInBounds' b j h) == 34) = true := hc
      simpa [uget_eq] using h2'
    have hb' : b.data[j.toNat]'(usizeInBounds' b j h) ≠ 92 := by
      have h2' : ¬ (b.uget j (usizeInBounds' b j h) == 92) = true := hbEsc
      simpa [uget_eq] using h2'
    have hlt' : b.data[j.toNat]'(usizeInBounds' b j h) < 32 := hlt
    rw [show (0 : USize).toNat = 0 from rfl]
    exact (strCloseN_ctrl b.data j.toNat (usizeInBounds' b j h) hc' hb' hlt').symm
  | case6 j h c hc hbEsc hlt ih =>
    have hc' : b.data[j.toNat]'(usizeInBounds' b j h) ≠ 34 := by
      have h2' : ¬ (b.uget j (usizeInBounds' b j h) == 34) = true := hc
      simpa [uget_eq] using h2'
    have hb' : b.data[j.toNat]'(usizeInBounds' b j h) ≠ 92 := by
      have h2' : ¬ (b.uget j (usizeInBounds' b j h) == 92) = true := hbEsc
      simpa [uget_eq] using h2'
    have hlt' : ¬ b.data[j.toNat]'(usizeInBounds' b j h) < 32 := hlt
    have hstep := usizeStep b j h
    rw [ih, hstep]
    exact (strCloseN_other b.data j.toNat (j.toNat + 1) rfl (usizeInBounds' b j h) hc' hb'
      hlt').symm
  | case7 j h =>
    rw [show (0 : USize).toNat = 0 from rfl]
    exact (strCloseN_end b.data j.toNat (usizeGe b j h64 hsize h)).symm

end strClose

end ConAgua.Scan

