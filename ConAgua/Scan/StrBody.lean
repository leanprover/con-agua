module

public import ConAgua.Scan.StrLink
import ConAgua.Scan.Link
public import ConAgua.Scan.Values

@[expose] public section

/-!
# A string con-leche reads, and its body

`scanString_body`: when con-leche's `scanString` reads a string `s` at `v`, ending at `e`, the body
`[v + 1, e - 1)` decodes (`unescapeGo` on the sliced body, which is `decN` of the scanner's slow
paths) to `s`: with escapes, that is how `scanString` decodes it; without, `unescapeGo` of the body
is `String.fromUTF8?` of the whole body (`unescapeGo_noesc`).
-/

open L ConLeche.Frontend ConAgua.Scan ConAgua.Scan.StrLink

namespace ConAgua.Scan.StrBody

theorem fromUTF8?_toByteArray' (a : ByteArray) (str : String) (h : String.fromUTF8? a = some str) :
    str.toByteArray = a := by
  unfold String.fromUTF8? at h
  split at h
  · cases h; rfl
  · cases h

/-! ## A body without escapes -/

theorem unescapeGo_noesc (h64 : System.Platform.numBits = 64) (B : ByteArray) (hB : B.size < 2 ^ 63)
    (str : String) (hno : ∀ i (hi : i < B.size), B[i] ≠ 92) (hF : String.fromUTF8? B = some str) :
    ConLeche.Frontend.unescapeGo B 0 "" = .ok str := by
  have hu := usize_toNat_eq B h64 (by omega)
  have hS := fromUTF8?_toByteArray' _ _ hF
  by_cases h0 : 0 < B.size
  · have e0 : (0 : USize) = USize.ofNat 0 := rfl
    rw [e0, unescapeGo_run h64 B hB 0 h0 (hno 0 h0) ""]
    have hr := runEnd_spec h64 B hB (USize.ofNat (0 + 1)) (by rw [usz h64 _ (by omega)]; omega)
    generalize ConLeche.Frontend.runEnd B (USize.ofNat (0 + 1)) = K at hr ⊢
    obtain ⟨-, r2, -, r4⟩ := hr
    have hK : K.toNat = B.size := by
      refine Nat.le_antisymm r2 (Nat.le_of_not_lt fun hk => hno _ hk (r4 hk))
    rw [hK, ByteArray.extract_zero_size, hF]
    simp only
    rw [unescapeGo_end _ _ (fun h => by rw [USize.lt_iff_toNat_lt, hu] at h; omega),
      String.empty_append]
  · rw [unescapeGo_end _ _ (fun h => by rw [USize.lt_iff_toNat_lt, hu] at h; simp at h; omega)]
    have hBe : B = ByteArray.empty := by
      rw [← ByteArray.extract_zero_size (b := B)]
      exact ByteArray.extract_eq_empty_iff.mpr (by omega)
    rw [hBe, ← String.toByteArray_empty] at hS
    rw [String.toByteArray_inj.mp hS]

theorem hasEscape_false (h64 : System.Platform.numBits = 64) (b : ByteArray) (hsize : b.size < 2 ^ 63)
    (j e : USize) (h : hasEscape b j e = false) :
    ∀ k (hk : k < b.size), j.toNat ≤ k → k < e.toNat → b[k] ≠ 92 := by
  fun_induction hasEscape b j e with
  | case1 j hj hlt hc => simp at h
  | case2 j hj hlt hc ih =>
    intro k hk h1 h2
    have := usizeStep b j hj
    by_cases hkj : k = j.toNat
    · subst hkj
      have hc' : ¬ (b.uget j (usizeInBounds b j hj) == 92) = true := hc
      simpa [uget_eq'] using hc'
    · exact ih h k hk (by omega) h2
  | case3 j hj hlt => intro k hk h1 h2; exact absurd (USize.lt_iff_toNat_lt.mpr (by omega)) hlt
  | case4 j hj =>
    intro k hk h1 h2
    have := usizeGe b j h64 (by omega) hj
    have : b.data.size = b.size := rfl
    omega

/-- **The body of a string con-leche reads decodes to the string.** -/
theorem scanString_body (h64 : System.Platform.numBits = 64) (b : ByteArray) (hsize : b.size < 2 ^ 63)
    (v e : USize) (s : String) (h : scanString b v = .ok s e) :
    v.toNat + 2 ≤ e.toNat ∧ e.toNat ≤ b.size ∧
    unescapeGo (b.extract (v.toNat + 1) (e.toNat - 1)) 0 "" = .ok s := by
  unfold ConLeche.Frontend.scanString at h
  split at h
  · cases h
  rename_i hq
  have hv : v < b.usize := by
    refine Classical.byContradiction fun hn => ?_
    have h0 : byteAt b v = 0 := by unfold byteAt; rw [dite_eq_right hn]
    rw [h0] at hq; exact hq (by decide)
  have hv1 : (v + 1).toNat = v.toNat + 1 := usizeStep b v hv
  have hsc := strClose_toNat_eq b h64 (by omega) (v + 1)
  dsimp only at h
  split at h
  · cases h
  rename_i hz
  have hz' : strClose b (v + 1) ≠ 0 := by simpa using hz
  have hcn : L.Examples.strCloseN b.data (v + 1).toNat ≠ 0 := by
    rw [← hsc]; intro h0; exact hz' (USize.toNat_inj.mp (by rw [h0]; rfl))
  have hbd := L.Examples.strCloseN_bounds b.data (v + 1).toNat hcn
  have hbs : b.data.size = b.size := rfl
  have hE : (strClose b (v + 1) + 1).toNat = (strClose b (v + 1)).toNat + 1 := by
    have hlt : (strClose b (v + 1)).toNat + 1 < USize.size := by
      rw [hsc, USize.size_eq_two_pow, h64]; omega
    rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt hlt]
  split at h
  · rename_i hesc
    split at h
    · rename_i str' hstr
      simp only [ScanRes.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by rw [hE, hsc]; omega, by rw [hE, hsc]; omega, ?_⟩
      rw [hE, Nat.add_sub_cancel, ← hv1]; exact hstr
    · cases h
  · rename_i hesc
    split at h
    · rename_i str' hstr
      simp only [ScanRes.ok.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by rw [hE, hsc]; omega, by rw [hE, hsc]; omega, ?_⟩
      have hno := hasEscape_false h64 b hsize _ _ (by simpa using hesc)
      rw [hE, Nat.add_sub_cancel, ← hv1]
      have hBs : (b.extract (v + 1).toNat (strClose b (v + 1)).toNat).size =
          (strClose b (v + 1)).toNat - (v + 1).toNat := by rw [ByteArray.size_extract]; omega
      exact unescapeGo_noesc h64 (b.extract (v + 1).toNat (strClose b (v + 1)).toNat) (by omega) _
        (fun i hi => by
          rw [ByteArray.getElem_extract]
          exact hno _ (by omega) (by omega) (by omega)) hstr
    · cases h

end ConAgua.Scan.StrBody
