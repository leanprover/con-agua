module

public import ConAgua.Scan.Str
import ConAgua.Census.Attr
public import ConLeche.Frontend.Scan.Fast
import ConAgua.Scan.Link
import ConAgua.Scan.Utf8Link
import Std.Tactic.BVDecide.Normalize.Prop
import ConAgua.L.WordOff

@[expose] public section

/-!
# `scan_string` against con-leche's `scanString`

con-leche's `unescape` collects the unescaped bytes and validates them with `String.fromUTF8?` at
the end; the validator's model `unescN` stores nothing and validates each raw run between escapes
on its own (`utf8ValidN`). This file proves the two agree.

* `utf8ValidN_eq`: `utf8_valid(s, e)` is `IsValidUTF8` of the bytes `[s, e)` (the decode loop
  `ByteArray.utf8Decode?.go` without output, `valid_go`, after `ConAgua.Scan.loop_go`).
* `valid_split`: the UTF-8 of one character (which begins with a lead byte, so its position is a
  character boundary) splits validity: `X ++ [c].utf8Encode ++ Y` is valid iff `X` and `Y` are.
  Hence (`valid_append`) the collected bytes `A ++ run`, where `A` ends with an escape's
  character (`EndsChar`), are valid iff `A` and the raw run are.
* `escCL`: con-leche's escape at a backslash as a function (`unescape_esc`); `unescN_esc`: the
  model at a backslash checks the run, then continues where `escCL` does (bytes via `byteAt_eq`,
  `hex4_eq`, `hex3_eq`; positions in `b` are `pw s n` for body position `n`).
* `unesc_main`: the induction; `unescape_isSome_iff`/`unescN_eq`: statement 2.
* `hasEscape_iff`, `scanString_eq`: statement 3.
-/

namespace ConAgua.Scan.StrLink
open L L.Scan.Utf8 L.Scan.Str ConLeche.Frontend ConAgua.Scan

/-! ## `utf8_valid` -/

theorem valid_go (b : Array UInt8) (k0 n : Word) (B : ByteArray)
    (hkn : n.toNat = k0.toNat + B.size) (hn : n.toNat + 4 < 2 ^ 64)
    (hB : ∀ t (h : t < B.size), b.getD (k0.toNat + t) 0 = B[t])
    (i : Nat) (acc : Array Char) (hi : i ≤ B.size) :
    utf8ValidN b (k0 + UInt64.ofNat i) n =
      if (ByteArray.utf8Decode?.go B i acc hi).isSome then 1 else 0 := by
  fun_induction ByteArray.utf8Decode?.go B i acc hi with
  | case1 i acc hi h1 h2 =>
    have hk := L.toNat_add_ofNat_of_lt k0 i (by omega)
    have hch := utf8CharN_eq b (k0 + UInt64.ofNat i) n B i h1 (by omega) hn
      (fun t ht => by rw [hk, Nat.add_assoc]; exact hB (i + t) ht)
    rw [h2] at hch
    rw [utf8ValidN, ite_eq_left (by rw [UInt64.lt_iff_toNat_lt, hk]; omega), hch]
    simp [encChar]
  | case2 i acc hi h1 c h2 ih =>
    have hk := L.toNat_add_ofNat_of_lt k0 i (by omega)
    have hsz := ByteArray.le_size_of_utf8DecodeChar?_eq_some h2
    have hpos := c.utf8Size_pos
    have h4 := c.utf8Size_le_four
    have hch := utf8CharN_eq b (k0 + UInt64.ofNat i) n B i h1 (by omega) hn
      (fun t ht => by rw [hk, Nat.add_assoc]; exact hB (i + t) ht)
    rw [h2] at hch
    simp only [encChar] at hch
    have hlen : (UInt64.ofNat c.utf8Size).toNat = c.utf8Size :=
      UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
    have hk' : k0 + UInt64.ofNat i + UInt64.ofNat c.utf8Size = k0 + UInt64.ofNat (i + c.utf8Size) := by
      rw [UInt64.ofNat_add, UInt64.add_assoc]
    have hstep : k0 + UInt64.ofNat i < k0 + UInt64.ofNat i + UInt64.ofNat c.utf8Size := by
      rw [UInt64.lt_iff_toNat_lt, hk', L.toNat_add_ofNat_of_lt k0 (i + c.utf8Size) (by omega), hk]; omega
    rw [utf8ValidN, ite_eq_left (by rw [UInt64.lt_iff_toNat_lt, hk]; omega), hch]
    simp only [show ¬ UInt64.ofNat c.utf8Size = 0 from fun h => by
      have := congrArg UInt64.toNat h; rw [hlen] at this; simp at this; omega, ite_false,
      hstep, ite_true]
    rw [hk', ih]
  | case3 i acc hi h1 =>
    have hk := L.toNat_add_ofNat_of_lt k0 i (by omega)
    rw [utf8ValidN, ite_eq_right (by rw [UInt64.lt_iff_toNat_lt, hk]; omega)]
    simp

/-- Statement 1: `utf8_valid(s, e)` is `String.fromUTF8?` on the bytes `[s, e)`. -/
theorem utf8ValidN_eq (b : ByteArray) (hsize : b.size < 2 ^ 63) (s e : Word)
    (he : e.toNat ≤ b.size) :
    utf8ValidN b.data s e = if (b.extract s.toNat e.toNat).IsValidUTF8 then 1 else 0 := by
  by_cases hse : s.toNat < e.toNat
  · generalize hB : b.extract s.toNat e.toNat = B
    have hBs : B.size = e.toNat - s.toNat := by rw [← hB, ByteArray.size_extract]; omega
    have hl := valid_go b.data s e B (by omega) (by omega)
      (fun t ht => by
        subst hB
        rw [ByteArray.getElem_extract]
        have := ByteArray.getElem_extract_aux ht
        simp [Array.getD, this]; rfl) 0 #[] (Nat.zero_le _)
    rw [show s + UInt64.ofNat 0 = s by simp] at hl
    rw [hl]
    have hd : B.utf8Decode? = ByteArray.utf8Decode?.go B 0 #[] (by simp) := rfl
    rw [← hd]
    by_cases hv : B.IsValidUTF8
    · simp [hv, ByteArray.isSome_utf8Decode?_iff.mpr hv]
    · rw [ite_eq_right hv, ite_eq_right (fun h => hv (ByteArray.isSome_utf8Decode?_iff.mp h))]
  · rw [utf8ValidN, ite_eq_right (by rw [UInt64.lt_iff_toNat_lt]; exact hse)]
    rw [(ByteArray.extract_eq_empty_iff.mpr (by omega))]
    simp

theorem utf8ValidN_eq_fromUTF8 (b : ByteArray) (hsize : b.size < 2 ^ 63) (s e : Word)
    (he : e.toNat ≤ b.size) :
    utf8ValidN b.data s e = if (String.fromUTF8? (b.extract s.toNat e.toNat)).isSome then 1 else 0 := by
  rw [utf8ValidN_eq b hsize s e he]
  simp [String.fromUTF8?]


/-! ## Words and `USize` positions in the body -/

/-- The word position in `b` of the body position `n` (the body starts at `s`). -/
def pw (s : Word) (n : Nat) : Word := UInt64.ofNat (s.toNat + n)

theorem pw_addk (s : Word) (n k : Nat) : pw s n + UInt64.ofNat k = pw s (n + k) := by
  simp only [pw, ← UInt64.ofNat_add, Nat.add_assoc]
theorem pw_add1 (s : Word) (n : Nat) : pw s n + 1 = pw s (n + 1) := pw_addk s n 1
theorem pw_add2 (s : Word) (n : Nat) : pw s n + 2 = pw s (n + 2) := pw_addk s n 2
theorem pw_add3 (s : Word) (n : Nat) : pw s n + 3 = pw s (n + 3) := pw_addk s n 3
theorem pw_add6 (s : Word) (n : Nat) : pw s n + 6 = pw s (n + 6) := pw_addk s n 6
theorem pw_add7 (s : Word) (n : Nat) : pw s n + 7 = pw s (n + 7) := pw_addk s n 7
theorem pw_add8 (s : Word) (n : Nat) : pw s n + 8 = pw s (n + 8) := pw_addk s n 8
theorem pw_add12 (s : Word) (n : Nat) : pw s n + 12 = pw s (n + 12) := pw_addk s n 12

theorem pw_toNat (s : Word) (n : Nat) (h : s.toNat + n < 2 ^ 64) : (pw s n).toNat = s.toNat + n :=
  UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)

theorem uofs (n : Nat) : USize.ofNat n + 1 = USize.ofNat (n + 1) := by rw [USize.ofNat_add]; rfl

theorem usz (h64 : System.Platform.numBits = 64) (m : Nat) (hm : m < 2 ^ 64) :
    (USize.ofNat m).toNat = m :=
  USize.toNat_ofNat_of_lt' (by rw [usize_size_eq64 h64]; exact hm)

theorem uget_eq' (a : ByteArray) (i : USize) (h : i.toNat < a.size) : a.uget i h = a[i.toNat] := rfl

/-- An `Option Nat` (con-leche's `hexVal`, `hex4`) as the model's `(ok, value)`. -/
def optW : Option Nat → Word × Word
  | some v => (1, UInt64.ofNat v)
  | none => (0, 0)

@[refines ConLeche.Frontend.hexVal]
theorem hexVal_eq (c : UInt8) : hexValN c.toUInt64 = optW (ConLeche.Frontend.hexVal c) :=
  u8_all (P := fun c => hexValN c.toUInt64 = optW (ConLeche.Frontend.hexVal c)) (by decide +kernel) c

theorem hexVal_lt (c : UInt8) : (ConLeche.Frontend.hexVal c).all (· < 16) = true :=
  u8_all (P := fun c => (ConLeche.Frontend.hexVal c).all (· < 16) = true) (by decide +kernel) c

theorem hex4_comb (A X Y Z : Option Nat) :
    (if (optW A).1 = 0 ∨ (optW X).1 = 0 ∨ (optW Y).1 = 0 ∨ (optW Z).1 = 0 then ((0 : Word), (0 : Word))
      else (1, (((optW A).2 * 16 + (optW X).2) * 16 + (optW Y).2) * 16 + (optW Z).2)) =
    optW (do
      let a ← A
      let c ← X
      let d ← Y
      let e ← Z
      some (((a * 16 + c) * 16 + d) * 16 + e)) := by
  rcases A with _ | a <;> rcases X with _ | x <;> rcases Y with _ | y <;> rcases Z with _ | z
  all_goals first
    | (simp [optW]; done)
    | (change _ = optW (some (((a * 16 + x) * 16 + y) * 16 + z))
       simp [optW, UInt64.ofNat_add, UInt64.ofNat_mul])

/-- con-leche's `hex4` is below `65536`. -/
theorem hex4_lt (B : ByteArray) (j : USize) (v : Nat) (h : ConLeche.Frontend.hex4 B j = some v) :
    v < 65536 := by
  unfold ConLeche.Frontend.hex4 at h
  have l1 := hexVal_lt (byteAt B j)
  have l2 := hexVal_lt (byteAt B (j + 1))
  have l3 := hexVal_lt (byteAt B (j + 1 + 1))
  have l4 := hexVal_lt (byteAt B (j + 1 + 1 + 1))
  revert l1 l2 l3 l4 h
  cases ConLeche.Frontend.hexVal (byteAt B j) <;> cases ConLeche.Frontend.hexVal (byteAt B (j + 1)) <;>
    cases ConLeche.Frontend.hexVal (byteAt B (j + 1 + 1)) <;>
    cases ConLeche.Frontend.hexVal (byteAt B (j + 1 + 1 + 1)) <;> simp
  intros; omega

section body
variable (h64 : System.Platform.numBits = 64) (b : ByteArray) (hsize : b.size < 2 ^ 63) (s e : Word)
    (hse : s.toNat ≤ e.toNat) (he : e.toNat ≤ b.size)
include h64 hsize hse he

omit h64 hsize hse in
theorem body_size : (b.extract s.toNat e.toNat).size = e.toNat - s.toNat := by
  rw [ByteArray.size_extract]; omega

theorem body_usize : (b.extract s.toNat e.toNat).usize.toNat = e.toNat - s.toNat := by
  rw [usize_toNat_eq _ h64 (by rw [body_size b s e he]; omega), body_size b s e he]

theorem byteAt_eq (m : Nat) (hm : m ≤ e.toNat - s.toNat + 16) :
    byteE b.data e (pw s m) = (byteAt (b.extract s.toNat e.toNat) (USize.ofNat m)).toUInt64 := by
  have hu := body_usize h64 b hsize s e hse he
  have hp := pw_toNat s m (by omega)
  have hm' := usz h64 m (by omega)
  unfold byteE byteAt
  by_cases hlt : m < e.toNat - s.toNat
  · have h1 : USize.ofNat m < (b.extract s.toNat e.toNat).usize :=
      USize.lt_iff_toNat_lt.mpr (by rw [hm', hu]; omega)
    have h2 : pw s m < e := UInt64.lt_iff_toNat_lt.mpr (by rw [hp]; omega)
    simp only [h1, h2, dite_true, ite_true]
    simp only [byteW, hp, uget_eq', hm', ByteArray.getElem_extract]
    simp [Array.getD, show s.toNat + m < b.size by omega]
    rfl
  · have h1 : ¬ USize.ofNat m < (b.extract s.toNat e.toNat).usize := fun h => by
      rw [USize.lt_iff_toNat_lt, hm', hu] at h; omega
    have h2 : ¬ pw s m < e := fun h => by rw [UInt64.lt_iff_toNat_lt, hp] at h; omega
    simp only [h1, h2, dite_false, ite_false]
    rfl

theorem byteW_eq (m : Nat) (hm : m < e.toNat - s.toNat) (h) :
    byteW b.data (pw s m) = ((b.extract s.toNat e.toNat).uget (USize.ofNat m) h).toUInt64 := by
  have hp := pw_toNat s m (by omega)
  have hm' := usz h64 m (by omega)
  simp only [byteW, hp, uget_eq', hm', ByteArray.getElem_extract]
  simp [Array.getD, show s.toNat + m < b.size by omega]
  rfl

theorem hex4_eq (m : Nat) (hm : m ≤ e.toNat - s.toNat + 12) :
    hex4N b.data e (pw s m) = optW (ConLeche.Frontend.hex4 (b.extract s.toNat e.toNat) (USize.ofNat m)) := by
  unfold hex4N ConLeche.Frontend.hex4
  simp only [pw_add1, pw_add2, pw_add3, uofs,
    byteAt_eq h64 b hsize s e hse he m (by omega), byteAt_eq h64 b hsize s e hse he (m + 1) (by omega),
    byteAt_eq h64 b hsize s e hse he (m + 2) (by omega), byteAt_eq h64 b hsize s e hse he (m + 3) (by omega),
    hexVal_eq, Nat.add_assoc]
  exact hex4_comb _ _ _ _

end body


/-! ## con-leche's `unescapeGo`, one step at a time -/

theorem u8eq (x : UInt8) (k : UInt64) : (x.toUInt64 = k) ↔ x.toNat = k.toNat := by
  rw [← UInt64.toNat_inj, UInt8.toNat_toUInt64]
theorem u8beq (x k : UInt8) : (x == k) = true ↔ x.toNat = k.toNat := by
  rw [beq_iff_eq, UInt8.toNat_inj]
theorem u8bne (x k : UInt8) : (x != k) = true ↔ ¬ x.toNat = k.toNat := by
  rw [bne_iff_ne, ne_eq, UInt8.toNat_inj]

/-- The escape at the backslash at `j` in con-leche's `unescapeGo`: the character it contributes
and where the body continues, or the error. -/
def escCL (B : ByteArray) (j : USize) : Except ErrTag (Char × USize) :=
  let d := byteAt B (j + 1)
  if d == 117 then
    match ConLeche.Frontend.hex4 B (j + 1 + 1) with
    | none => .error .badEscape
    | some u =>
      let j6 := j + 1 + 1 + 1 + 1 + 1 + 1
      if u < 0xD800 || 0xE000 ≤ u then
        if j < j6 then .ok (Char.ofNat u, j6) else .error .noProgress
      else if 0xDC00 ≤ u then .error .badSurrogate
      else if byteAt B j6 == 92 && byteAt B (j6 + 1) == 117 then
        match ConLeche.Frontend.hex4 B (j6 + 1 + 1) with
        | none => .error .badEscape
        | some u2 =>
          if 0xDC00 ≤ u2 && u2 < 0xE000 then
            let j12 := j6 + 1 + 1 + 1 + 1 + 1 + 1
            if j < j12 then .ok (Char.ofNat (0x10000 + (u - 0xD800) * 0x400 + (u2 - 0xDC00)), j12)
            else .error .noProgress
          else .error .badSurrogate
      else .error .badSurrogate
  else
    match ConLeche.Frontend.escChar d with
    | some v => if j < j + 1 + 1 then .ok (Char.ofNat v, j + 1 + 1) else .error .noProgress
    | none => .error .badEscape

theorem unescapeGo_esc (h64 : System.Platform.numBits = 64) (B : ByteArray) (hB : B.size < 2 ^ 63)
    (n : Nat) (hn : n < B.size) (hc : B[n] = 92) (acc : String) :
    ConLeche.Frontend.unescapeGo B (USize.ofNat n) acc =
      match escCL B (USize.ofNat n) with
      | .error t => .error t
      | .ok (c, j') => ConLeche.Frontend.unescapeGo B j' (acc.push c) := by
  have hu := usize_toNat_eq B h64 (by omega)
  have hn' := usz h64 n (by omega)
  have h1 : USize.ofNat n < B.usize := USize.lt_iff_toNat_lt.mpr (by omega)
  rw [ConLeche.Frontend.unescapeGo]
  simp only [h1, dite_true, uget_eq', hn', hc, beq_self_eq_true, ite_true]
  unfold escCL
  dsimp only
  by_cases hd : (byteAt B (USize.ofNat n + 1) == 117) = true
  · simp only [hd, ite_true]
    cases ConLeche.Frontend.hex4 B (USize.ofNat n + 1 + 1) with
    | none => rfl
    | some u =>
      dsimp only
      by_cases h1 : (decide (u < 55296) || decide (57344 ≤ u)) = true
      · simp only [h1, ite_true]
        by_cases hj : USize.ofNat n < USize.ofNat n + 1 + 1 + 1 + 1 + 1 + 1
        · simp only [hj, dite_true, ite_true]
        · simp only [hj, dite_false, ite_false]
      simp only [h1, Bool.false_eq_true, ite_false]
      by_cases h2 : 56320 ≤ u
      · simp only [h2, ite_true]
      simp only [h2, ite_false]
      by_cases h3 : (byteAt B (USize.ofNat n + 1 + 1 + 1 + 1 + 1 + 1) == 92 &&
          byteAt B (USize.ofNat n + 1 + 1 + 1 + 1 + 1 + 1 + 1) == 117) = true
      · simp only [h3, ite_true]
        cases ConLeche.Frontend.hex4 B (USize.ofNat n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) with
        | none => rfl
        | some u2 =>
          dsimp only
          by_cases h4 : (decide (56320 ≤ u2) && decide (u2 < 57344)) = true
          · simp only [h4, ite_true]
            by_cases hj : USize.ofNat n <
                USize.ofNat n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
            · simp only [hj, dite_true, ite_true]
            · simp only [hj, dite_false, ite_false]
          · simp only [h4, Bool.false_eq_true, ite_false]
      · simp only [h3, Bool.false_eq_true, ite_false]
  · simp only [hd, Bool.false_eq_true, ite_false]
    cases ConLeche.Frontend.escChar (byteAt B (USize.ofNat n + 1)) with
    | none => rfl
    | some v =>
      dsimp only
      by_cases hj : USize.ofNat n < USize.ofNat n + 1 + 1
      · simp only [hj, dite_true, ite_true]
      · simp only [hj, dite_false, ite_false]

/-- Where con-leche's raw run from `j` ends: the next backslash, or the end. -/
theorem runEnd_spec (h64 : System.Platform.numBits = 64) (B : ByteArray) (hB : B.size < 2 ^ 63)
    (j : USize) (hj : j.toNat ≤ B.size) :
    j.toNat ≤ (ConLeche.Frontend.runEnd B j).toNat ∧ (ConLeche.Frontend.runEnd B j).toNat ≤ B.size ∧
      (∀ x (hx : x < B.size), j.toNat ≤ x → x < (ConLeche.Frontend.runEnd B j).toNat → B[x] ≠ 92) ∧
      (∀ hk : (ConLeche.Frontend.runEnd B j).toNat < B.size,
        B[(ConLeche.Frontend.runEnd B j).toNat] = 92) := by
  have hu := usize_toNat_eq B h64 (by omega)
  fun_induction ConLeche.Frontend.runEnd B j with
  | case1 j h hc =>
    refine ⟨Nat.le_refl _, by omega, fun x _ h1 h2 => by omega, fun hk => ?_⟩
    have : (B.uget j (usizeInBounds B j h) == 92) = true := hc
    simpa [uget_eq'] using this
  | case2 j h hc ih =>
    have hs := usizeStep B j h
    have hj' := USize.lt_iff_toNat_lt.mp h
    obtain ⟨a1, a2, a3, a4⟩ := ih (by omega)
    refine ⟨by omega, a2, fun x hx h1 h2 => ?_, a4⟩
    by_cases hx' : x = j.toNat
    · subst hx'
      have : ¬ (B.uget j (usizeInBounds B j h) == 92) = true := hc
      simpa [uget_eq'] using this
    · exact a3 x hx (by omega) h2
  | case3 j h =>
    have : B.size ≤ j.toNat := by
      have := USize.not_lt.mp h; rw [USize.le_iff_toNat_le, hu] at this; exact this
    exact ⟨Nat.le_refl _, hj, fun x hx h1 h2 => by omega, fun hk => by omega⟩

theorem unescapeGo_end (B : ByteArray) (j : USize) (h : ¬ j < B.usize) (acc : String) :
    ConLeche.Frontend.unescapeGo B j acc = .ok acc := by
  rw [ConLeche.Frontend.unescapeGo, dite_eq_right h]

/-- A raw run: decoded by `String.fromUTF8?` up to `runEnd`. -/
theorem unescapeGo_run (h64 : System.Platform.numBits = 64) (B : ByteArray) (hB : B.size < 2 ^ 63)
    (n : Nat) (hn : n < B.size) (hc : B[n] ≠ 92) (acc : String) :
    ConLeche.Frontend.unescapeGo B (USize.ofNat n) acc =
      match String.fromUTF8? (B.extract n (ConLeche.Frontend.runEnd B (USize.ofNat (n + 1))).toNat) with
      | none => .error .badUtf8
      | some str => ConLeche.Frontend.unescapeGo B (ConLeche.Frontend.runEnd B (USize.ofNat (n + 1)))
          (acc ++ str) := by
  have hu := usize_toNat_eq B h64 (by omega)
  have hn' := usz h64 n (by omega)
  have h1 : USize.ofNat n < B.usize := USize.lt_iff_toNat_lt.mpr (by omega)
  have hr := runEnd_spec h64 B hB (USize.ofNat (n + 1)) (by rw [usz h64 _ (by omega)]; omega)
  rw [usz h64 _ (by omega)] at hr
  have hlt : USize.ofNat n < ConLeche.Frontend.runEnd B (USize.ofNat (n + 1)) :=
    USize.lt_iff_toNat_lt.mpr (by rw [hn']; omega)
  rw [ConLeche.Frontend.unescapeGo]
  have hc' : ¬ (B.uget (USize.ofNat n) (usizeInBounds B _ h1) == 92) = true := by
    simpa [uget_eq', hn'] using hc
  simp only [h1, dite_true, hc', Bool.false_eq_true, ite_false, uofs, hn']
  cases String.fromUTF8? (B.extract n (ConLeche.Frontend.runEnd B (USize.ofNat (n + 1))).toNat) with
  | none => rfl
  | some str => simp only [hlt, dite_true]


/-! ## The model, one step at a time -/

section model
variable (h64 : System.Platform.numBits = 64) (b : ByteArray) (hsize : b.size < 2 ^ 63) (s e : Word)
    (hse : s.toNat ≤ e.toNat) (he : e.toNat ≤ b.size)
include h64 hsize hse he

/-- The model skips a run of plain bytes. -/
theorem unescN_skip (r : Word) : ∀ d n, n + d ≤ e.toNat - s.toNat →
    (∀ x, n ≤ x → x < n + d → (b.extract s.toNat e.toNat)[x]! ≠ 92) →
    unescN b.data (pw s n) e r = unescN b.data (pw s (n + d)) e r := by
  intro d
  induction d with
  | zero => intro n _ _; rfl
  | succ d ih =>
    intro n hn hx
    have hBs := body_size b s e he
    have hp0 := pw_toNat s n (by omega)
    have hds : b.data.size = b.size := rfl
    have hcond1 : pw s n < UInt64.ofNat b.data.size := by
      rw [UInt64.lt_iff_toNat_lt, hp0, UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]; omega
    have hcond2 : pw s n < e := by rw [UInt64.lt_iff_toNat_lt, hp0]; omega
    have hbw := byteW_eq h64 b hsize s e hse he n (by omega)
      (by rw [usz h64 n (by omega), hBs]; omega)
    have hne : byteW b.data (pw s n) ≠ 92 := by
      rw [hbw, uget_eq']
      have := hx n (Nat.le_refl _) (by omega)
      rw [getElem!_pos _ _ (by omega)] at this
      simp only [usz h64 n (by omega)]
      intro h; apply this; rw [u8eq] at h; exact UInt8.toNat_inj.mp h
    have hl1 : pw s n < pw s n + 1 := by
      rw [UInt64.lt_iff_toNat_lt, pw_add1, hp0, pw_toNat s _ (by omega)]; omega
    rw [unescN_plain b.data (pw s n) e r (pw s n + 1) rfl hcond1 hcond2 hne hl1, pw_add1,
      ih (n + 1) (by omega) (fun x h1 h2 => hx x (by omega) (by omega))]
    congr 2; omega

omit h64 in
/-- At a backslash, the model checks the run `[r, k)` and then goes on as from a fresh run at
`k`. -/
theorem unescN_restart (k r : Nat) (hk : k < e.toNat - s.toNat)
    (hc : byteW b.data (pw s k) = 92) :
    unescN b.data (pw s k) e (pw s r) =
      if utf8ValidN b.data (pw s r) (pw s k) = 0 then 0 else unescN b.data (pw s k) e (pw s k) := by
  have hp0 := pw_toNat s k (by omega)
  have hds : b.data.size = b.size := rfl
  have hcond : pw s k < UInt64.ofNat b.data.size ∧ pw s k < e := by
    constructor <;> rw [UInt64.lt_iff_toNat_lt, hp0]
    · rw [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]; omega
    · omega
  have hv : utf8ValidN b.data (pw s k) (pw s k) = 1 := utf8ValidN_end _ _ _ (UInt64.lt_irrefl _)
  conv => rhs; rw [unescN]
  rw [unescN]
  simp only [hcond, and_self, dite_true, hc, ne_eq, not_true_eq_false, ite_false, hv,
    show ¬ (1 : Word) = 0 by decide]

/-- The model at a backslash: con-leche's escape (`escCL`), then a fresh run where it continues. -/
theorem unescN_esc (n : Nat) (hn : n < e.toNat - s.toNat) (hc : byteW b.data (pw s n) = 92) :
    unescN b.data (pw s n) e (pw s n) =
      match escCL (b.extract s.toNat e.toNat) (USize.ofNat n) with
      | .error _ => 0
      | .ok (_, j') => unescN b.data (pw s j'.toNat) e (pw s j'.toNat) := by
  have hp : ∀ k, k ≤ 16 → (pw s (n + k)).toNat = s.toNat + n + k := fun k hk => by
    rw [pw_toNat s _ (by omega)]; omega
  have hp0 := pw_toNat s n (by omega)
  have hds : b.data.size = b.size := rfl
  have hcond : pw s n < UInt64.ofNat b.data.size ∧ pw s n < e := by
    constructor <;> rw [UInt64.lt_iff_toNat_lt, hp0]
    · rw [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]; omega
    · omega
  have hlt : ∀ k, k ≤ 16 → 0 < k → pw s n < pw s (n + k) := fun k hk hk0 => by
    rw [UInt64.lt_iff_toNat_lt, hp0, hp k hk]; omega
  have hlU : ∀ k, k ≤ 16 → 0 < k → USize.ofNat n < USize.ofNat (n + k) := fun k hk hk0 =>
    USize.lt_iff_toNat_lt.mpr (by rw [usz h64 _ (by omega), usz h64 _ (by omega)]; omega)
  have hu : ∀ k, k ≤ 16 → (USize.ofNat (n + k)).toNat = n + k := fun k hk => usz h64 _ (by omega)
  have hv : utf8ValidN b.data (pw s n) (pw s n) = 1 := utf8ValidN_end _ _ _ (UInt64.lt_irrefl _)
  have h10 : ¬ (1 : Word) = 0 := by decide
  rw [unescN]
  simp only [hcond, and_self, dite_true, hc, ne_eq, not_true_eq_false, ite_false, hv, h10]
  unfold uNextN escCL ConLeche.Frontend.escChar
  dsimp only
  simp only [uofs, pw_add1, pw_add2, pw_add6, pw_add7, pw_add8, pw_add12, Nat.add_assoc, Nat.reduceAdd,
    byteAt_eq h64 b hsize s e hse he (n + 1) (by omega),
    byteAt_eq h64 b hsize s e hse he (n + 6) (by omega),
    byteAt_eq h64 b hsize s e hse he (n + 7) (by omega),
    hex4_eq h64 b hsize s e hse he (n + 2) (by omega),
    hex4_eq h64 b hsize s e hse he (n + 8) (by omega)]
  have hl2 := hlt 2 (by omega) (by omega)
  have hl6 := hlt 6 (by omega) (by omega)
  have hl12 := hlt 12 (by omega) (by omega)
  have hU2 := hlU 2 (by omega) (by omega)
  have hU6 := hlU 6 (by omega) (by omega)
  have hU12 := hlU 12 (by omega) (by omega)
  have hu2 := hu 2 (by omega)
  have hu6 := hu 6 (by omega)
  have hu12 := hu 12 (by omega)
  have hnz : ¬ pw s n < 0 := fun h => by simp at h
  generalize byteAt (b.extract s.toNat e.toNat) (USize.ofNat (n + 1)) = d
  generalize byteAt (b.extract s.toNat e.toNat) (USize.ofNat (n + 6)) = d6
  generalize byteAt (b.extract s.toNat e.toNat) (USize.ofNat (n + 7)) = d7
  have hb4 := hex4_lt (b.extract s.toNat e.toNat) (USize.ofNat (n + 2))
  have hb8 := hex4_lt (b.extract s.toNat e.toNat) (USize.ofNat (n + 8))
  generalize ConLeche.Frontend.hex4 (b.extract s.toNat e.toNat) (USize.ofNat (n + 2)) = H4 at hb4 ⊢
  generalize ConLeche.Frontend.hex4 (b.extract s.toNat e.toNat) (USize.ofNat (n + 8)) = H8 at hb8 ⊢
  simp only [u8eq, u8beq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, UInt64.reduceToNat,
    UInt8.reduceToNat]
  by_cases h117 : d.toNat = 117
  · have hn34 : ¬ (d.toNat = 34 ∨ d.toNat = 92 ∨ d.toNat = 47 ∨ d.toNat = 98 ∨ d.toNat = 102 ∨
        d.toNat = 110 ∨ d.toNat = 114 ∨ d.toNat = 116) := by omega
    simp only [h117, ite_true, not_true_eq_false, Nat.reduceEqDiff, or_self, ite_false]
    rcases H4 with _ | u
    · simp [optW]
    have hu4 := hb4 u rfl
    have hU : (UInt64.ofNat u).toNat = u := UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
    simp only [optW, h10, ite_false, UInt64.lt_iff_toNat_lt (a := UInt64.ofNat u),
      UInt64.le_iff_toNat_le (b := UInt64.ofNat u), hU, UInt64.reduceToNat]
    by_cases hv1 : u < 55296 ∨ 57344 ≤ u
    · simp only [hv1, ite_true, hl6, hU6, hu6]
    simp only [hv1, ite_false]
    by_cases hv2 : 56320 ≤ u
    · simp only [hv2, ite_true, hnz, ite_false]
    simp only [hv2, ite_false]
    by_cases hcont : d6.toNat = 92 ∧ d7.toNat = 117
    · obtain ⟨c1, c2⟩ := hcont
      simp only [c1, c2, true_and, and_self, ite_true]
      rcases H8 with _ | u2
      · simp [hnz]
      have hu8 := hb8 u2 rfl
      have hU' : (UInt64.ofNat u2).toNat = u2 :=
        UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
      simp only [h10, ne_eq, not_false_eq_true, true_and, UInt64.lt_iff_toNat_lt (a := UInt64.ofNat u2),
        UInt64.le_iff_toNat_le (b := UInt64.ofNat u2), hU', UInt64.reduceToNat]
      by_cases hv3 : 56320 ≤ u2 ∧ u2 < 57344
      · simp only [hv3, and_self, ite_true, hl12, hU12, hu12]
      · have hv3' : ¬ (56320 ≤ u2 ∧ u2 < 57344) := hv3
        simp only [hv3', ite_false, hnz]
    · have hc' : ¬ (d6.toNat = 92 ∧ d7.toNat = 117) := hcont
      simp only [show ∀ P : Prop, ¬ (d6.toNat = 92 ∧ d7.toNat = 117 ∧ P) from
        fun P h => hc' ⟨h.1, h.2.1⟩, hc', ite_false, hnz]
  · simp only [h117, ite_false]
    by_cases h1 : d.toNat = 34
    · simp only [h1, true_or, ite_true, hl2, hU2, hu2, Nat.reduceEqDiff]
    by_cases h2 : d.toNat = 92 ∨ d.toNat = 47 ∨ d.toNat = 98 ∨ d.toNat = 102 ∨ d.toNat = 110 ∨
        d.toNat = 114 ∨ d.toNat = 116
    · rcases h2 with h | h | h | h | h | h | h <;>
        simp only [h, true_or, or_true, ite_true, ite_false, hl2, hU2, hu2, Nat.reduceEqDiff]
    obtain ⟨h2, h3, h4, h5, h6, h7, h8⟩ := by simpa only [not_or] using h2
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, or_self, ite_false, not_false_eq_true, ite_true]

end model

/-- Where an escape continues: two, six or twelve bytes on. -/
theorem escCL_next (B : ByteArray) (n : Nat) (c : Char) (j' : USize)
    (h : escCL B (USize.ofNat n) = .ok (c, j')) :
    ∃ k, 2 ≤ k ∧ k ≤ 12 ∧ j' = USize.ofNat (n + k) := by
  unfold escCL at h
  simp only [uofs, Nat.add_assoc, Nat.reduceAdd] at h
  repeat' split at h
  all_goals first
    | (simp only [reduceCtorEq] at h; done)
    | (simp only [Except.ok.injEq, Prod.mk.injEq] at h
       exact ⟨_, by omega, by omega, h.2.symm⟩)

/-- The induction: con-leche's `unescapeGo` on the body from `n` succeeds exactly when the model
from the fresh run at `n` answers `1`. -/
theorem unesc_main (h64 : System.Platform.numBits = 64) (b : ByteArray) (hsize : b.size < 2 ^ 63)
    (s e : Word) (hse : s.toNat ≤ e.toNat) (he : e.toNat ≤ b.size) (n : Nat)
    (hnL : n ≤ e.toNat - s.toNat + 12) (acc : String) :
    (ConLeche.Frontend.unescapeGo (b.extract s.toNat e.toNat) (USize.ofNat n) acc).isOk = true ↔
      unescN b.data (pw s n) e (pw s n) = 1 := by
  induction hm : e.toNat - s.toNat - n using Nat.strongRecOn generalizing n acc with
  | _ m ih =>
  have hBs := body_size b s e he
  have hu := body_usize h64 b hsize s e hse he
  have hds : b.data.size = b.size := rfl
  have hn' := usz h64 n (by omega)
  have hp0 := pw_toNat s n (by omega)
  by_cases hnl : n < e.toNat - s.toNat
  · have hbw := byteW_eq h64 b hsize s e hse he n hnl (by rw [hn', hBs]; exact hnl)
    by_cases hc : (b.extract s.toNat e.toNat)[n]'(by omega) = 92
    · -- an escape
      have hc' : byteW b.data (pw s n) = 92 := by rw [hbw, uget_eq']; simp only [hn', hc]; rfl
      rw [unescapeGo_esc h64 _ (by omega) n (by omega) hc acc,
        unescN_esc h64 b hsize s e hse he n hnl hc']
      cases hE : escCL (b.extract s.toNat e.toNat) (USize.ofNat n) with
      | error t => simp [Except.isOk, Except.toBool]
      | ok p =>
        obtain ⟨c, j'⟩ := p
        obtain ⟨k, hk2, hk12, rfl⟩ := escCL_next _ n c j' hE
        simp only
        rw [usz h64 _ (by omega)]
        exact ih (e.toNat - s.toNat - (n + k)) (by omega) (n + k) (by omega) _ rfl
    · -- a raw run, up to the next backslash
      have hc' : (b.extract s.toNat e.toNat)[n] ≠ 92 := hc
      rw [unescapeGo_run h64 _ (by omega) n (by omega) hc' acc]
      have hr := runEnd_spec h64 (b.extract s.toNat e.toNat) (by omega) (USize.ofNat (n + 1))
        (by rw [usz h64 _ (by omega)]; omega)
      rw [usz h64 _ (by omega)] at hr
      generalize ConLeche.Frontend.runEnd (b.extract s.toNat e.toNat) (USize.ofNat (n + 1)) = K at hr ⊢
      obtain ⟨r1, r2, r3, r4⟩ := hr
      have hkn : K.toNat = n + (K.toNat - n) := by omega
      have hskip := unescN_skip h64 b hsize s e hse he (pw s n) (K.toNat - n) n (by omega)
        (fun x h1 h2 => by
          rw [getElem!_pos _ _ (by omega)]
          by_cases hx : x = n
          · subst hx; exact hc'
          · exact r3 x (by omega) (by omega) (by omega))
      rw [← hkn] at hskip
      rw [hskip]
      have hpk := pw_toNat s K.toNat (by omega)
      have hext : (b.extract s.toNat e.toNat).extract n K.toNat =
          b.extract (pw s n).toNat (pw s K.toNat).toNat := by
        rw [ByteArray.extract_extract, hp0, hpk, Nat.min_eq_left (by omega)]
      by_cases hk : K.toNat < e.toNat - s.toNat
      · -- the run ends at a backslash
        have hbk := byteW_eq h64 b hsize s e hse he K.toNat hk
          (by rw [usz h64 _ (by omega), hBs]; exact hk)
        have hck : byteW b.data (pw s K.toNat) = 92 := by
          rw [hbk, uget_eq']; simp only [USize.ofNat_toNat]
          rw [r4 (by omega)]; rfl
        rw [unescN_restart b hsize s e hse he K.toNat n hk hck,
          utf8ValidN_eq_fromUTF8 b hsize (pw s n) (pw s K.toNat) (by omega), ← hext]
        cases hF : String.fromUTF8? ((b.extract s.toNat e.toNat).extract n K.toNat) with
        | none => simp [Except.isOk, Except.toBool]
        | some str =>
          simp only [Option.isSome_some, ite_true, show ¬ (1 : Word) = 0 by decide, ite_false]
          have := ih (e.toNat - s.toNat - K.toNat) (by omega) K.toNat (by omega) (acc ++ str) rfl
          rwa [USize.ofNat_toNat] at this
      · -- the run ends the body
        have hKe : K.toNat = e.toNat - s.toNat := by omega
        have hpe : pw s K.toNat = e := by
          apply UInt64.toNat_inj.mp; rw [hpk]; omega
        rw [unescN_end b.data (pw s K.toNat) e (pw s n) (fun h => by
            rw [hpe] at h; exact UInt64.lt_irrefl _ h.2),
          utf8ValidN_eq_fromUTF8 b hsize (pw s n) e he]
        have hext' : (b.extract s.toNat e.toNat).extract n K.toNat =
            b.extract (pw s n).toNat e.toNat := by rw [hext, hpe]
        rw [← hext']
        have hend : ¬ K < (b.extract s.toNat e.toNat).usize := fun h => by
          rw [USize.lt_iff_toNat_lt, hu] at h; omega
        cases hF : String.fromUTF8? ((b.extract s.toNat e.toNat).extract n K.toNat) with
        | none => simp [Except.isOk, Except.toBool]
        | some str =>
          simp [unescapeGo_end _ _ hend, Except.isOk, Except.toBool]
  · -- the end of the body
    have h1 : ¬ USize.ofNat n < (b.extract s.toNat e.toNat).usize := fun h => by
      rw [USize.lt_iff_toNat_lt, hn', hu] at h; omega
    rw [unescapeGo_end _ _ h1]
    have h2 : ¬ (pw s n < UInt64.ofNat b.data.size ∧ pw s n < e) := fun h => by
      have := h.2; rw [UInt64.lt_iff_toNat_lt, hp0] at this; omega
    rw [unescN_end b.data (pw s n) e (pw s n) h2,
      utf8ValidN_end _ _ _ (fun h => by rw [UInt64.lt_iff_toNat_lt, hp0] at h; omega)]
    simp [Except.isOk, Except.toBool]

/-! ## The models answer `0` or `1` -/

theorem utf8ValidN_01 (b : Array UInt8) (k n : Word) : utf8ValidN b k n = 0 ∨ utf8ValidN b k n = 1 := by
  fun_induction utf8ValidN b k n <;> simp_all

theorem unescN_01 (b : Array UInt8) (j e r : Word) : unescN b j e r = 0 ∨ unescN b j e r = 1 := by
  fun_induction unescN b j e r <;> simp_all [utf8ValidN_01]

/-- Statement 2: con-leche's `unescapeGo` on the body `[s, e)` (sliced out) succeeds exactly when
the model answers `1`. -/
theorem unescN_eq (h64 : System.Platform.numBits = 64) (b : ByteArray)
    (hsize : b.size < 2 ^ 63) (s e : Word) (hse : s ≤ e) (he : e.toNat ≤ b.size) :
    unescN b.data s e s =
      if (ConLeche.Frontend.unescapeGo (b.extract s.toNat e.toNat) 0 "").isOk then 1 else 0 := by
  have h := unesc_main h64 b hsize s e (UInt64.le_iff_toNat_le.mp hse) he 0 (by omega) ""
  have hs : pw s 0 = s := by simp [pw]
  have h0 : USize.ofNat 0 = 0 := rfl
  rw [hs, h0] at h
  rcases unescN_01 b.data s e s with h0 | h1
  · rw [h0, ite_eq_right]; intro hc; rw [h.mp hc] at h0; cases h0
  · rw [h1, ite_eq_left (h.mpr h1)]

/-! ## `has_escape` -/

theorem hasEscapeN_01 (b : Array UInt8) (j e : Nat) :
    L.Scan.Leaves.hasEscapeN b j e = 0 ∨ L.Scan.Leaves.hasEscapeN b j e = 1 := by
  fun_induction L.Scan.Leaves.hasEscapeN b j e <;> simp_all

theorem hasEscape_iff (h64 : System.Platform.numBits = 64) (b : ByteArray) (hsize : b.size < 2 ^ 63)
    (j e : USize) :
    hasEscape b j e = true ↔ L.Scan.Leaves.hasEscapeN b.data j.toNat e.toNat = 1 := by
  fun_induction hasEscape b j e with
  | case1 j h hlt hc =>
    have hc' : b.data[j.toNat]'(usizeInBounds' b j h) = 92 := by
      have h2 : (b.uget j (usizeInBounds' b j h) == 92) = true := hc
      simpa [uget_eq] using h2
    simp [L.Scan.Leaves.hasEscapeN_hit b.data j.toNat e.toNat (usizeInBounds' b j h)
      (USize.lt_iff_toNat_lt.mp hlt) hc']
  | case2 j h hlt hc ih =>
    have hc' : b.data[j.toNat]'(usizeInBounds' b j h) ≠ 92 := by
      have h2 : ¬ (b.uget j (usizeInBounds' b j h) == 92) = true := hc
      simpa [uget_eq] using h2
    rw [ih, L.Scan.Leaves.hasEscapeN_miss b.data j.toNat e.toNat (j + 1).toNat (usizeStep b j h)
      (usizeInBounds' b j h) (USize.lt_iff_toNat_lt.mp hlt) hc']
  | case3 j h hlt =>
    simp [L.Scan.Leaves.hasEscapeN_past b.data j.toNat e.toNat (usizeInBounds' b j h)
      (Nat.le_of_not_lt (fun h' => hlt (USize.lt_iff_toNat_lt.mpr h')))]
  | case4 j h =>
    simp [L.Scan.Leaves.hasEscapeN_end b.data j.toNat e.toNat (usizeGe b j h64 (by omega) h)]

/-! ## `scan_string` -/

/-- A scanner's result as the validator's word: the position after it, or `0`. -/
def okW {α : Type} : ScanRes α → Word
  | .ok _ p => p.toUInt64
  | .err _ => 0

/-- Statement 3: the validator's `scan_string` model is con-leche's `scanString`, position for
position. -/
theorem scanString_eq (h64 : System.Platform.numBits = 64) (b : ByteArray) (hsize : b.size < 2 ^ 63)
    (i : USize) : okW (ConLeche.Frontend.scanString b i) = scanStringN b.data i.toUInt64 := by
  have hbs : b.data.size = b.size := rfl
  have hiu : i.toUInt64.toNat = i.toNat := USize.toNat_toUInt64 i
  have hbsz : (UInt64.ofNat b.data.size).toNat = b.size :=
    UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  unfold ConLeche.Frontend.scanString scanStringN
  by_cases hi : i.toNat < b.size
  · have hiU : i < b.usize :=
      USize.lt_iff_toNat_lt.mpr (by rw [usize_toNat_eq b h64 (by omega)]; exact hi)
    have hba : byteAt b i = b[i.toNat] := by simp only [byteAt, hiU, dite_true]; rfl
    have hbw : byteW b.data i.toUInt64 = b[i.toNat].toUInt64 := by
      simp only [byteW, hiu, Array.getD, hbs, hi, dite_true]; rfl
    have hc1 : i.toUInt64 < UInt64.ofNat b.data.size := by rw [UInt64.lt_iff_toNat_lt, hiu, hbsz]; exact hi
    have hi1 : (i + 1).toNat = i.toNat + 1 := usizeStep b i hiU
    have hi1' : (i.toUInt64 + 1).toNat = i.toNat + 1 := by
      rw [UInt64.toNat_add, hiu]; simp; omega
    simp only [hba, hbw, hc1, true_and, u8eq, u8bne, UInt64.reduceToNat, UInt8.reduceToNat, hi1']
    by_cases hq : ¬ b[i.toNat].toNat = 34
    · simp [hq, okW]
    simp only [hq, ite_false]
    have hsc := strClose_toNat_eq b h64 (by omega) (i + 1)
    rw [hi1] at hsc
    rw [← hsc]
    generalize strClose b (i + 1) = e at hsc ⊢
    have hE : UInt64.ofNat e.toNat = e.toUInt64 := by
      apply UInt64.toNat_inj.mp; rw [USize.toNat_toUInt64, UInt64.toNat_ofNat_of_lt'
        (by have := USize.toNat_lt_two_pow_numBits e; rw [h64] at this; simp [UInt64.size]; omega)]
    rw [hE]
    have hq' : b[i.toNat].toNat = 34 := Classical.not_not.mp hq
    simp only [hq', ite_true]
    by_cases he0 : e = 0
    · subst he0; simp [okW]
    have heN : L.Examples.strCloseN b.data (i.toNat + 1) ≠ 0 := fun h => he0 (USize.toNat_inj.mp (by
      rw [hsc, h]; rfl))
    obtain ⟨hb1, hb2⟩ := L.Examples.strCloseN_bounds b.data (i.toNat + 1) heN
    have hEne : ¬ e.toUInt64 = 0 := fun h => he0 (USize.toNat_inj.mp (by
      have := congrArg UInt64.toNat h; rw [USize.toNat_toUInt64] at this; rw [this]; rfl))
    have heq0 : (e == 0) = false := by simpa using he0
    have he1 : (e + 1).toUInt64 = e.toUInt64 + 1 := by
      apply UInt64.toNat_inj.mp
      rw [USize.toNat_toUInt64, UInt64.toNat_add, USize.toNat_toUInt64, USize.toNat_add]
      simp only [USize.toNat_one, UInt64.toNat_one, usize_size_eq64 h64]
    have hs1 : (i.toUInt64 + 1).toNat = (i + 1).toNat := by rw [hi1', hi1]
    simp only [heq0, hEne, Bool.false_eq_true, ite_false, USize.toNat_toUInt64]
    have hhe := hasEscape_iff h64 b hsize (i + 1) e
    rw [hi1] at hhe
    rcases hasEscapeN_01 b.data (i.toNat + 1) e.toNat with h0 | h1
    · have hf : hasEscape b (i + 1) e = false := by
        cases hh : hasEscape b (i + 1) e
        · rfl
        · rw [hhe.mp hh] at h0; cases h0
      have hv := utf8ValidN_eq_fromUTF8 b hsize (i.toUInt64 + 1) e.toUInt64
        (by rw [USize.toNat_toUInt64]; omega)
      rw [hs1, USize.toNat_toUInt64] at hv
      have h00 : UInt64.ofNat 0 = 0 := rfl
      simp only [hf, Bool.false_eq_true, ite_false, h0, h00, ne_eq, not_true_eq_false, hv]
      cases String.fromUTF8? (b.extract (i + 1).toNat e.toNat) <;> simp [okW, he1]
    · have ht : hasEscape b (i + 1) e = true := hhe.mpr h1
      have hu := unescN_eq h64 b hsize (i.toUInt64 + 1) e.toUInt64
        (by rw [UInt64.le_iff_toNat_le, hi1', USize.toNat_toUInt64]; omega)
        (by rw [USize.toNat_toUInt64]; omega)
      rw [hs1, USize.toNat_toUInt64] at hu
      have h10 : ¬ UInt64.ofNat 1 = 0 := by decide
      simp only [ht, ite_true, h1, ne_eq, h10, not_false_eq_true, hu]
      cases ConLeche.Frontend.unescapeGo (b.extract (i + 1).toNat e.toNat) 0 "" <;>
        simp [okW, he1, Except.isOk, Except.toBool]
  · have hiU : ¬ i < b.usize := fun h => by
      rw [USize.lt_iff_toNat_lt, usize_toNat_eq b h64 (by omega)] at h; exact hi h
    have hc1 : ¬ i.toUInt64 < UInt64.ofNat b.data.size := by
      rw [UInt64.lt_iff_toNat_lt, hiu, hbsz]; exact hi
    have hba0 : byteAt b i = 0 := by simp only [byteAt, hiU, dite_false]
    have hcond : ¬ (i.toUInt64 < UInt64.ofNat b.data.size ∧ byteW b.data i.toUInt64 = 34) :=
      fun h => hc1 h.1
    simp only [hcond, ite_false, hba0]
    simp [okW]

end ConAgua.Scan.StrLink
