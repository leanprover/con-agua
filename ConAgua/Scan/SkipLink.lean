module

public import ConAgua.Scan.Skip
public import ConLeche.Frontend.Scan.Scanner
import ConAgua.Census.Attr
import ConAgua.Scan.Link
import ConAgua.Scan.WordLink
import ConAgua.Scan.LeafLink
import ConAgua.Scan.LitLink
import ConAgua.Scan.StrLink
import ConLeche.Verify.Scan.Kit
import ConLeche.Verify.Scan.Scalars

@[expose] public section

/-!
# `skip_value` against con-leche's `skipValue`

The models of `ConAgua.Scan.Skip` are con-leche's seven skippers with word positions; under
`System.Platform.numBits = 64` a `USize` is its word (`ConAgua.Scan.WordLink`). Each skipper's
step (`skipValue_step` …) unfolds both sides once and matches them arm for arm, given the
equations at the positions it calls; `skip_eqs` assembles them by induction on con-leche's measure
`5 * (b.size - i) + rank`. A string arm reads `scanString` through `StrLink.scanString_eq`: every
failure, a string that is no `String` included, is `0`.
-/

namespace ConAgua.Scan.SkipLink

open ConLeche.Frontend
open ConAgua.Scan
open L (Word)
open L.Scan.Utf8 (byteW)
open L.Scan.Skip (skipValueN skipArrayRestN skipElementsN skipAfterElementN skipObjectRestN
  skipMembersN skipAfterMemberN wsW ByteIs)

private theorem lit_ull : (L.Scan.Lit.LITS.drop 10).take 3 = lit "ull" := by rw [lit_eq_toByteArray]; rfl
private theorem lit_rue : (L.Scan.Lit.LITS.drop 1).take 3 = lit "rue" := by rw [lit_eq_toByteArray]; rfl
private theorem lit_alse : (L.Scan.Lit.LITS.drop 5).take 4 = lit "alse" := by rw [lit_eq_toByteArray]; rfl

section
variable (b : ByteArray)

/-- Equations at a position, as the steps read them. -/
abbrev VEq (i : USize) : Prop := (skipValue b i).toUInt64 = skipValueN b.data i.toUInt64
abbrev AEq (i : USize) : Prop := (skipArrayRest b i).toUInt64 = skipArrayRestN b.data i.toUInt64
abbrev EEq (i : USize) : Prop := (skipElements b i).toUInt64 = skipElementsN b.data i.toUInt64
abbrev AEEq (i : USize) : Prop :=
  (skipAfterElement b i).toUInt64 = skipAfterElementN b.data i.toUInt64
abbrev OEq (i : USize) : Prop := (skipObjectRest b i).toUInt64 = skipObjectRestN b.data i.toUInt64
abbrev MEq (i : USize) : Prop := (skipMembers b i).toUInt64 = skipMembersN b.data i.toUInt64
abbrev AMEq (i : USize) : Prop :=
  (skipAfterMember b i).toUInt64 = skipAfterMemberN b.data i.toUInt64

end

section
variable (b : ByteArray) (h64 : System.Platform.numBits = 64) (hsize : b.size < 2 ^ 63)
include h64 hsize

/-! ## The kit -/

theorem ws_eq (i : USize) : (skipWs b i).toUInt64 = wsW b.data i.toUInt64 := by
  rw [skipWs_toUInt64_eq b h64 (by omega), wsW, USize.toNat_toUInt64]

theorem usize_eq : b.usize.toUInt64 = UInt64.ofNat b.data.size :=
  usize_toUInt64_eq b h64 (by omega)

theorem lt_usize_iff (i : USize) : i < b.usize ↔ i.toUInt64 < UInt64.ofNat b.data.size := by
  rw [lt_toUInt64_iff, usize_eq b h64 hsize]

omit h64 hsize in
theorem le_iff (a c : USize) : a ≤ c ↔ a.toUInt64 ≤ c.toUInt64 := by
  rw [USize.le_iff_toNat_le, UInt64.le_iff_toNat_le]
  simp [USize.toNat_toUInt64]

omit hsize in
theorem add_num (i : USize) (k : Nat) :
    (i + OfNat.ofNat k).toUInt64 = i.toUInt64 + (OfNat.ofNat k : Word) := by
  rw [add_toUInt64 h64, ofNat_toUInt64 h64]

omit hsize in
theorem add_one (i : USize) : (i + 1).toUInt64 = i.toUInt64 + 1 := add_num h64 i 1

/-- `byteAt b j == c` for a byte `c ≠ 0` is `ByteIs`: past the end `byteAt` reads `0`. -/
theorem byteAt_beq (j : USize) (c : UInt8) (w : Word) (hw : c.toUInt64 = w) (hc : c ≠ 0) :
    (byteAt b j == c) = true ↔ ByteIs b.data j.toUInt64 w := by
  subst hw
  have h := byteAt_toUInt64_eq b j h64 (by omega)
  unfold ByteIs
  rw [beq_iff_eq, ← h]
  constructor
  · intro hb
    refine ⟨?_, by rw [hb]⟩
    rw [← lt_usize_iff b h64 hsize]
    refine Classical.byContradiction fun hn => hc ?_
    rw [← hb]; simp only [byteAt, hn, dite_false]
  · rintro ⟨_, hb⟩
    exact UInt8.toUInt64_inj.mp hb

/-- A string `scanString` accepts ends after its start, inside the input. -/
theorem scanString_ok_bounds (v : USize) {x : String} {e : USize} (h : scanString b v = .ok x e) :
    0 < e.toNat ∧ e.toNat ≤ b.size := by
  unfold scanString at h
  split at h
  · cases h
  have hsc := strClose_toNat_eq b h64 (by omega) (v + 1)
  dsimp only at h
  generalize hE : strClose b (v + 1) = E at h hsc
  split at h
  · cases h
  have hE0 : E ≠ 0 := by simpa using ‹¬ (E == 0) = true›
  have hN : L.Examples.strCloseN b.data (v + 1).toNat ≠ 0 := by
    rw [← hsc]; intro h0; exact hE0 (USize.toNat_inj.mp (by rw [h0]; rfl))
  have hb := (L.Examples.strCloseN_bounds b.data _ hN).2
  have hds : b.data.size = b.size := rfl
  have he : e = E + 1 := by
    split at h <;> (split at h <;> first | (cases h; rfl) | cases h)
  subst he
  rw [USize.toNat_add, h64]
  simp only [USize.toNat_one, Nat.reducePow]
  omega

/-- `scanString`'s result as `skipValue` reads it. -/
theorem scanString_skip (i : USize) :
    (match scanString b i with | .ok _ e => e | .err _ => 0 : USize).toUInt64 =
      if L.Scan.IsBad (L.Scan.Str.scanStringN b.data i.toUInt64) then 0
      else L.Scan.Str.scanStringN b.data i.toUInt64 := by
  rw [← StrLink.scanString_eq h64 b hsize i]
  cases hr : scanString b i with
  | ok x e =>
    have := scanString_ok_bounds b h64 hsize i hr
    have hnb : ¬ L.Scan.IsBad e.toUInt64 :=
      L.Scan.not_isBad_of_lt (by rw [USize.toNat_toUInt64]; omega)
    simp [resW, hnb]
  | err t =>
    rcases errW_zero_or_bad t.what with h | h <;> simp [resW, h, L.Scan.isBad_zero]

/-- `scanString` fails exactly when its word is `0` or a code; else the word is the end. -/
theorem scanString_cases (i : USize) :
    (∃ t, scanString b i = .err t) ∧
        (L.Scan.Str.scanStringN b.data i.toUInt64 = 0 ∨ L.Scan.IsBad (L.Scan.Str.scanStringN b.data i.toUInt64)) ∨
      ∃ x e, scanString b i = .ok x e ∧ L.Scan.Str.scanStringN b.data i.toUInt64 = e.toUInt64 ∧
        ¬ (e.toUInt64 = 0 ∨ L.Scan.IsBad e.toUInt64) := by
  rw [← StrLink.scanString_eq h64 b hsize i]
  cases hr : scanString b i with
  | ok x e =>
    have := scanString_ok_bounds b h64 hsize i hr
    refine .inr ⟨x, e, rfl, rfl, ?_⟩
    rintro (h | h)
    · have := congrArg UInt64.toNat h; simp [USize.toNat_toUInt64] at this; omega
    · exact L.Scan.not_isBad_of_lt (by rw [USize.toNat_toUInt64]; omega) h
  | err t =>
    refine .inl ⟨⟨t, rfl⟩, ?_⟩
    rcases errW_zero_or_bad t.what with h | h <;> simp [resW, h]

/-! ## The steps -/

omit h64 hsize in
theorem bne_true_iff (x c : UInt8) : (x != c) = true ↔ ¬ (x == c) = true := by
  simp [bne]

omit h64 hsize in
theorem eq_zero_iff (e : USize) : (e == 0) = true ↔ e.toUInt64 = 0 := by
  rw [beq_iff_eq, eq_toUInt64_iff]; rfl

theorem skipArrayRest_step (i : USize) (hE : i ≤ skipWs b i → EEq b (skipWs b i)) : AEq b i := by
  unfold AEq
  rw [skipArrayRest, skipArrayRestN, ← ws_eq b h64 hsize i]
  generalize skipWs b i = j at hE ⊢
  by_cases h1 : (byteAt b j == 93) = true
  · rw [ite_eq_left h1, ite_eq_left ((byteAt_beq b h64 hsize j 93 93 rfl (by decide)).mp h1), add_one h64]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ((byteAt_beq b h64 hsize j 93 93 rfl (by decide)).mpr h))]
    by_cases h2 : i ≤ j
    · rw [dite_eq_left h2, dite_eq_left ((le_iff i j).mp h2)]; exact hE h2
    · rw [dite_eq_right h2, dite_eq_right (fun h => h2 ((le_iff i j).mpr h))]; rfl

theorem skipObjectRest_step (i : USize) (hM : i ≤ skipWs b i → MEq b (skipWs b i)) : OEq b i := by
  unfold OEq
  rw [skipObjectRest, skipObjectRestN, ← ws_eq b h64 hsize i]
  generalize skipWs b i = j at hM ⊢
  by_cases h1 : (byteAt b j == 125) = true
  · rw [ite_eq_left h1, ite_eq_left ((byteAt_beq b h64 hsize j 125 125 rfl (by decide)).mp h1), add_one h64]
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ((byteAt_beq b h64 hsize j 125 125 rfl (by decide)).mpr h))]
    by_cases h2 : i ≤ j
    · rw [dite_eq_left h2, dite_eq_left ((le_iff i j).mp h2)]; exact hM h2
    · rw [dite_eq_right h2, dite_eq_right (fun h => h2 ((le_iff i j).mpr h))]; rfl

theorem skipElements_step (i : USize) (hV : VEq b i)
    (hAE : i < skipValue b i ∧ i < b.usize → AEEq b (skipValue b i)) : EEq b i := by
  unfold EEq
  rw [skipElements, skipElementsN, ← hV]
  generalize skipValue b i = e at hAE ⊢
  by_cases h1 : (e == 0) = true
  · rw [ite_eq_left h1, ite_eq_left ((eq_zero_iff e).mp h1)]; rfl
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ((eq_zero_iff e).mpr h))]
    by_cases h2 : i < e ∧ i < b.usize
    · rw [dite_eq_left h2, dite_eq_left ⟨(lt_toUInt64_iff _ _).mp h2.1, (lt_usize_iff b h64 hsize i).mp h2.2⟩]
      exact hAE h2
    · rw [dite_eq_right h2, dite_eq_right (fun h => h2 ⟨(lt_toUInt64_iff _ _).mpr h.1,
        (lt_usize_iff b h64 hsize i).mpr h.2⟩)]; rfl

theorem skipAfterElement_step (i : USize) (hE : ∀ k, i < k ∧ i < b.usize → EEq b k) :
    AEEq b i := by
  unfold AEEq
  rw [skipAfterElement, skipAfterElementN, ← ws_eq b h64 hsize i]
  dsimp only
  rw [← add_one h64, ← ws_eq b h64 hsize]
  generalize skipWs b (skipWs b i + 1) = k at hE ⊢
  generalize skipWs b i = j at hE ⊢
  by_cases h1 : (byteAt b j == 44) = true
  · rw [ite_eq_left h1, ite_eq_left ((byteAt_beq b h64 hsize j 44 44 rfl (by decide)).mp h1)]
    by_cases h2 : i < k ∧ i < b.usize
    · rw [dite_eq_left h2, dite_eq_left ⟨(lt_toUInt64_iff _ _).mp h2.1, (lt_usize_iff b h64 hsize i).mp h2.2⟩]
      exact hE k h2
    · rw [dite_eq_right h2, dite_eq_right (fun h => h2 ⟨(lt_toUInt64_iff _ _).mpr h.1,
        (lt_usize_iff b h64 hsize i).mpr h.2⟩)]; rfl
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ((byteAt_beq b h64 hsize j 44 44 rfl (by decide)).mpr h))]
    by_cases h3 : (byteAt b j == 93) = true
    · rw [ite_eq_left h3, ite_eq_left ((byteAt_beq b h64 hsize j 93 93 rfl (by decide)).mp h3), add_one h64]
    · rw [ite_eq_right h3, ite_eq_right (fun h => h3 ((byteAt_beq b h64 hsize j 93 93 rfl (by decide)).mpr h))]; rfl

theorem skipAfterMember_step (i : USize) (hM : ∀ k, i < k ∧ i < b.usize → MEq b k) :
    AMEq b i := by
  unfold AMEq
  rw [skipAfterMember, skipAfterMemberN, ← ws_eq b h64 hsize i]
  dsimp only
  rw [← add_one h64, ← ws_eq b h64 hsize]
  generalize skipWs b (skipWs b i + 1) = k at hM ⊢
  generalize skipWs b i = j at hM ⊢
  by_cases h1 : (byteAt b j == 44) = true
  · rw [ite_eq_left h1, ite_eq_left ((byteAt_beq b h64 hsize j 44 44 rfl (by decide)).mp h1)]
    by_cases h2 : i < k ∧ i < b.usize
    · rw [dite_eq_left h2, dite_eq_left ⟨(lt_toUInt64_iff _ _).mp h2.1, (lt_usize_iff b h64 hsize i).mp h2.2⟩]
      exact hM k h2
    · rw [dite_eq_right h2, dite_eq_right (fun h => h2 ⟨(lt_toUInt64_iff _ _).mpr h.1,
        (lt_usize_iff b h64 hsize i).mpr h.2⟩)]; rfl
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ((byteAt_beq b h64 hsize j 44 44 rfl (by decide)).mpr h))]
    by_cases h3 : (byteAt b j == 125) = true
    · rw [ite_eq_left h3, ite_eq_left ((byteAt_beq b h64 hsize j 125 125 rfl (by decide)).mp h3), add_one h64]
    · rw [ite_eq_right h3, ite_eq_right (fun h => h3 ((byteAt_beq b h64 hsize j 125 125 rfl (by decide)).mpr h))]; rfl

theorem skipMembers_step (i : USize) (hV : ∀ k, i < k ∧ i < b.usize → VEq b k)
    (hAM : ∀ e, i < e ∧ i < b.usize → AMEq b e) : MEq b i := by
  unfold MEq
  rw [skipMembers, skipMembersN]
  by_cases hb : (byteAt b i != 34) = true
  · have hb' : ¬ ByteIs b.data i.toUInt64 34 := fun h =>
      (bne_true_iff _ _).mp hb ((byteAt_beq b h64 hsize i 34 34 rfl (by decide)).mpr h)
    rw [ite_eq_left hb, ite_eq_right hb']; rfl
  · have hb' : ByteIs b.data i.toUInt64 34 :=
      (byteAt_beq b h64 hsize i 34 34 rfl (by decide)).mp (by simpa [bne] using hb)
    rw [ite_eq_right hb, ite_eq_left hb']
    rcases scanString_cases b h64 hsize i with ⟨⟨t, ht⟩, hs⟩ | ⟨x, e, hr, hs, hne⟩
    · rw [ht, ite_eq_left hs]; rfl
    · rw [hr, hs, ite_eq_right hne]
      dsimp only
      rw [← ws_eq b h64 hsize e, ← add_one h64, ← ws_eq b h64 hsize]
      generalize skipWs b (skipWs b e + 1) = k
      generalize skipWs b e = j
      by_cases h1 : (byteAt b j != 58) = true
      · have h1' : ¬ ByteIs b.data j.toUInt64 58 := fun h =>
          (bne_true_iff _ _).mp h1 ((byteAt_beq b h64 hsize j 58 58 rfl (by decide)).mpr h)
        rw [ite_eq_left h1, ite_eq_right h1']; rfl
      · have h1' : ByteIs b.data j.toUInt64 58 :=
          (byteAt_beq b h64 hsize j 58 58 rfl (by decide)).mp (by simpa [bne] using h1)
        rw [ite_eq_right h1, ite_eq_left h1']
        by_cases h2 : i < k ∧ i < b.usize
        · have h2' : i.toUInt64 < k.toUInt64 ∧ i.toUInt64 < UInt64.ofNat b.data.size :=
            ⟨(lt_toUInt64_iff _ _).mp h2.1, (lt_usize_iff b h64 hsize i).mp h2.2⟩
          rw [dite_eq_left h2, dite_eq_left h2', ← hV k h2]
          generalize skipValue b k = e₂
          by_cases h3 : (e₂ == 0) = true
          · rw [ite_eq_left h3, ite_eq_left ((eq_zero_iff e₂).mp h3)]; rfl
          · rw [ite_eq_right h3, ite_eq_right (fun h => h3 ((eq_zero_iff e₂).mpr h))]
            by_cases h4 : i < e₂ ∧ i < b.usize
            · rw [dite_eq_left h4, dite_eq_left ⟨(lt_toUInt64_iff _ _).mp h4.1,
                (lt_usize_iff b h64 hsize i).mp h4.2⟩]
              exact hAM e₂ h4
            · rw [dite_eq_right h4, dite_eq_right (fun h => h4 ⟨(lt_toUInt64_iff _ _).mpr h.1,
                (lt_usize_iff b h64 hsize i).mpr h.2⟩)]; rfl
        · rw [dite_eq_right h2, dite_eq_right (fun h => h2 ⟨(lt_toUInt64_iff _ _).mpr h.1,
            (lt_usize_iff b h64 hsize i).mpr h.2⟩)]; rfl

omit h64 hsize in
theorem u8w (c k : UInt8) (w : Word) (hw : k.toUInt64 = w) : c.toUInt64 = w ↔ (c == k) = true := by
  subst hw; rw [beq_iff_eq]; exact UInt8.toUInt64_inj

theorem skipValue_step (i : USize) (hA : i < b.usize → AEq b (i + 1))
    (hO : i < b.usize → OEq b (i + 1)) : VEq b i := by
  unfold VEq
  have hU : b.size < USize.size := by rw [USize.size_eq_two_pow, h64]; omega
  rw [skipValue, skipValueN]
  by_cases h : i < b.usize
  · have hW := (lt_usize_iff b h64 hsize i).mp h
    rw [dite_eq_left h, dite_eq_left hW]
    have hc : byteW b.data i.toUInt64 = (b.uget i (usizeInBounds b i h)).toUInt64 := by
      rw [← byteAt_toUInt64_eq b i h64 (by omega)]; simp only [byteAt, h, dite_true]
    rw [hc]
    generalize b.uget i (usizeInBounds b i h) = c
    simp only [u8w c 34 34 rfl, u8w c 91 91 rfl, u8w c 123 123 rfl, u8w c 110 110 rfl,
      u8w c 116 116 rfl, u8w c 102 102 rfl]
    by_cases c34 : (c == 34) = true
    · rw [ite_eq_left c34, ite_eq_left c34]; exact scanString_skip b h64 hsize i
    rw [ite_eq_right c34, ite_eq_right c34]
    by_cases c91 : (c == 91) = true
    · rw [ite_eq_left c91, ite_eq_left c91, ← add_one h64]; exact hA h
    rw [ite_eq_right c91, ite_eq_right c91]
    by_cases c123 : (c == 123) = true
    · rw [ite_eq_left c123, ite_eq_left c123, ← add_one h64]; exact hO h
    rw [ite_eq_right c123, ite_eq_right c123]
    by_cases c110 : (c == 110) = true
    · rw [ite_eq_left c110, ite_eq_left c110,
        matchLit_eq_N b (i + 1) hU "ull" 10 3 lit_ull (by decide) (size_toUTF8_lt "ull" 3 rfl (by decide)),
        ← add_one h64, USize.toNat_toUInt64]
      split <;> simp [add_num h64 i 4]
    rw [ite_eq_right c110, ite_eq_right c110]
    by_cases c116 : (c == 116) = true
    · rw [ite_eq_left c116, ite_eq_left c116,
        matchLit_eq_N b (i + 1) hU "rue" 1 3 lit_rue (by decide) (size_toUTF8_lt "rue" 3 rfl (by decide)),
        ← add_one h64, USize.toNat_toUInt64]
      split <;> simp [add_num h64 i 4]
    rw [ite_eq_right c116, ite_eq_right c116]
    by_cases c102 : (c == 102) = true
    · rw [ite_eq_left c102, ite_eq_left c102,
        matchLit_eq_N b (i + 1) hU "alse" 5 4 lit_alse (by decide) (size_toUTF8_lt "alse" 4 rfl (by decide)),
        ← add_one h64, USize.toNat_toUInt64]
      split <;> simp [add_num h64 i 5]
    rw [ite_eq_right c102, ite_eq_right c102, USize.toNat_toUInt64,
      ← numberEnd_toUInt64_eq b h64 (by omega) i]
    by_cases hx : numberEnd b i = i
    · simp [hx]
    · have hx' : ¬ (numberEnd b i).toUInt64 = i.toUInt64 := fun h => hx ((eq_toUInt64_iff _ _).mpr h)
      simp [hx, hx']
  · rw [dite_eq_right h, dite_eq_right (fun h' => h ((lt_usize_iff b h64 hsize i).mpr h'))]; rfl

/-! ## The induction on con-leche's measure -/

theorem skip_eqs (m : Nat) : ∀ i : USize,
    (5 * (b.size - i.toNat) + 2 < m → VEq b i) ∧ (5 * (b.size - i.toNat) + 4 < m → AEq b i) ∧
    (5 * (b.size - i.toNat) + 3 < m → EEq b i) ∧ (5 * (b.size - i.toNat) < m → AEEq b i) ∧
    (5 * (b.size - i.toNat) + 4 < m → OEq b i) ∧ (5 * (b.size - i.toNat) + 3 < m → MEq b i) ∧
    (5 * (b.size - i.toNat) < m → AMEq b i) := by
  induction m with
  | zero => intro i; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> omega
  | succ m ih =>
    intro i
    have st : ∀ {i : USize}, i < b.usize → (i + 1).toNat = i.toNat + 1 ∧ i.toNat < b.size :=
      fun {i} h => ⟨usizeStep b i h, usizeInBounds b i h⟩
    have lt : ∀ {a c : USize}, a < c → a.toNat < c.toNat := fun h => USize.lt_iff_toNat_lt.mp h
    have le : ∀ {a c : USize}, a ≤ c → a.toNat ≤ c.toNat := fun h => USize.le_iff_toNat_le.mp h
    refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_,
      fun hm => ?_⟩
    · exact skipValue_step b h64 hsize i
        (fun h => (ih (i + 1)).2.1 (by have := st h; omega))
        (fun h => (ih (i + 1)).2.2.2.2.1 (by have := st h; omega))
    · exact skipArrayRest_step b h64 hsize i (fun h => (ih _).2.2.1 (by have := le h; omega))
    · exact skipElements_step b h64 hsize i ((ih i).1 (by omega))
        (fun h => (ih _).2.2.2.1 (by have := lt h.1; have := st h.2; omega))
    · exact skipAfterElement_step b h64 hsize i
        (fun k h => (ih k).2.2.1 (by have := lt h.1; have := st h.2; omega))
    · exact skipObjectRest_step b h64 hsize i (fun h => (ih _).2.2.2.2.2.1 (by have := le h; omega))
    · exact skipMembers_step b h64 hsize i
        (fun k h => (ih k).1 (by have := lt h.1; have := st h.2; omega))
        (fun e h => (ih e).2.2.2.2.2.2 (by have := lt h.1; have := st h.2; omega))
    · exact skipAfterMember_step b h64 hsize i
        (fun k h => (ih k).2.2.2.2.2.1 (by have := lt h.1; have := st h.2; omega))

end

/-- **`skip_value`'s model is con-leche's `skipValue`**, position for position. -/
@[refines ConLeche.Frontend.skipValue]
theorem skipValue_eq (h64 : System.Platform.numBits = 64) (b : ByteArray) (hsize : b.size < 2 ^ 63)
    (i : USize) : (ConLeche.Frontend.skipValue b i).toUInt64 = skipValueN b.data i.toUInt64 :=
  (skip_eqs b h64 hsize (5 * (b.size - i.toNat) + 3) i).1 (by omega)

end ConAgua.Scan.SkipLink
