module

public import ConAgua.Scan.EscSpec
public import ConAgua.Scan.StrLink
import ConAgua.Scan.Link
import ConAgua.Scan.Utf8Link

@[expose] public section

/-!
# The slow paths' walk against con-leche's `unescapeGo`

`esc_eq`, `esc_digits`, `esc_hex` (`ConAgua.Scan.Esc`) walk a string body one decoded character at a time
(`esc_next`, model `escNextN`) and stop at the first character that is not ASCII. con-leche decodes
the whole body (`unescapeGo`: a raw run at once by `String.fromUTF8?`, an escape on its own) and
then compares. They agree because the text they compare with is ASCII:

* `unescapeGo_prefix`: what `unescapeGo` returns extends its accumulator.
* `fromUTF8?_ascii_cons`, `unescapeGo_ascii`: a raw ASCII byte other than a backslash is one
  character of its run, so con-leche's decoding can take it alone.
* `fromUTF8?_high`, `unescapeGo_high`: a raw byte `≥ 0x80` starts a non-ASCII character, or the
  body does not decode.
* `escNext_ok`, `escNext_bad`: one step of the walk against con-leche, at a body position.
* `escEqW_eq`, `escDigW_eq`, `escHexW_eq`, `keySlowW_eq`: the walks' models are `escEqN`,
  `escDigitsN`, `escHexN`, `keySlowN` (`ConAgua.Scan.EscSpec`).
* `hexValue?_isSome`: con-leche's `hexValue?` reads the string's UTF-8 bytes; it succeeds iff
  the string's characters are lowercase hexadecimal digits, an even number of them (a character
  `≥ 0x80` encodes with a first byte `≥ 0xC2`, no digit), so the walk can read characters.
-/

namespace L.Scan.Esc

open L L.Scan.Utf8 L.Scan.Str ConLeche.Frontend ConAgua.Scan ConAgua.Scan.StrLink

/-! ## The models -/

/-- `esc_next(j, e)`: the character at `j` of the body `[_, e)` and where the next one starts:
a raw byte below `0x80` other than a backslash, a short escape, or a `\u` escape of a value
below `0x80`; `(256, 0)` for anything else (a raw byte `≥ 0x80`, a bad escape, a `\u` escape of
a larger value). -/
def escNextN (b : Array UInt8) (e j : Word) : Word × Word :=
  if byteE b e j ≠ 92 then
    if 128 ≤ byteE b e j then (256, 0) else (byteE b e j, j + 1)
  else if byteE b e (j + 1) = 34 ∨ byteE b e (j + 1) = 92 ∨ byteE b e (j + 1) = 47 then
    (byteE b e (j + 1), j + 2)
  else if byteE b e (j + 1) = 98 then (8, j + 2)
  else if byteE b e (j + 1) = 102 then (12, j + 2)
  else if byteE b e (j + 1) = 110 then (10, j + 2)
  else if byteE b e (j + 1) = 114 then (13, j + 2)
  else if byteE b e (j + 1) = 116 then (9, j + 2)
  else if byteE b e (j + 1) ≠ 117 then (256, 0)
  else if (hex4N b e (j + 2)).1 = 0 ∨ 128 ≤ (hex4N b e (j + 2)).2 then (256, 0)
  else ((hex4N b e (j + 2)).2, j + 6)

/-- `esc_eq`'s loop from `j`, `k` characters matched: `1` if the rest of the body `[j, e)`
decodes to the rest of the slice `(o, n)` of `ESCW`, else `0`. -/
def escEqW (b : Array UInt8) (e o n j k : Word) : Word :=
  if j < e then
    if (escNextN b e j).1 = 256 then 0
    else if (escNextN b e j).2 ≤ j then 0
    else if n ≤ k then 0
    else if (escNextN b e j).1 ≠ (ESCW.getD (o + k).toNat 0).toUInt64 then 0
    else escEqW b e o n (escNextN b e j).2 (k + 1)
  else if k = n then 1 else 0
termination_by e.toNat - j.toNat
decreasing_by
  rename_i h1 _ h2 _ _
  rw [UInt64.not_le, UInt64.lt_iff_toNat_lt] at h2
  rw [UInt64.lt_iff_toNat_lt] at h1
  omega

/-- `esc_digits`'s loop from `j` (`k`: a digit seen): `1` if the rest of the body `[j, e)`
decodes to decimal digits and the whole has at least one, else `0`. -/
def escDigW (b : Array UInt8) (e j k : Word) : Word :=
  if j < e then
    if (escNextN b e j).1 = 256 then 0
    else if (escNextN b e j).2 ≤ j then 0
    else if (escNextN b e j).1 < 48 ∨ 57 < (escNextN b e j).1 then 0
    else escDigW b e (escNextN b e j).2 1
  else k
termination_by e.toNat - j.toNat
decreasing_by
  rename_i h1 _ h2 _
  rw [UInt64.not_le, UInt64.lt_iff_toNat_lt] at h2
  rw [UInt64.lt_iff_toNat_lt] at h1
  omega

/-- `esc_hex`'s loop from `j` (`k`: the parity of the digits seen): `1` if the rest of the body
`[j, e)` decodes to lowercase hexadecimal digits and the whole has an even number of them, else
`0`. -/
def escHexW (b : Array UInt8) (e j k : Word) : Word :=
  if j < e then
    if (escNextN b e j).1 = 256 then 0
    else if (escNextN b e j).2 ≤ j then 0
    else if (escNextN b e j).1 < 48 ∨ (57 < (escNextN b e j).1 ∧ (escNextN b e j).1 < 97) ∨
        102 < (escNextN b e j).1 then 0
    else escHexW b e (escNextN b e j).2 (1 - k)
  else if k = 0 then 1 else 0
termination_by e.toNat - j.toNat
decreasing_by
  rename_i h1 _ h2 _
  rw [UInt64.not_le, UInt64.lt_iff_toNat_lt] at h2
  rw [UInt64.lt_iff_toNat_lt] at h1
  omega

/-- `key_slow`'s loop from spelling `t` (at offset `off` in `ESCW`): `t' + 1` for the first
spelling `t' ≥ t` that the key's body `[i + 1, ke)` decodes to, `0` if there is none. -/
def keySlowW (b : Array UInt8) (i ke t off : Word) : Word :=
  if t < 71 then
    if escEqW b ke off (escKeyLen.getD t.toNat 0).toUInt64 (i + 1) 0 ≠ 0 then t + 1
    else keySlowW b i ke (t + 1) (off + (escKeyLen.getD t.toNat 0).toUInt64)
  else 0
termination_by 71 - t.toNat
decreasing_by
  rename_i h1 _
  rw [UInt64.lt_iff_toNat_lt] at h1
  rw [UInt64.toNat_add]
  simp at h1 ⊢
  omega

/-! ## con-leche's decoding -/

/-- What `unescapeGo` returns extends its accumulator. -/
theorem unescapeGo_prefix (B : ByteArray) (j : USize) (acc s : String)
    (h : ConLeche.Frontend.unescapeGo B j acc = .ok s) : acc.toList <+: s.toList := by
  fun_induction ConLeche.Frontend.unescapeGo B j acc generalizing s
  all_goals first
    | (simp at h; done)
    | (simp only [Except.ok.injEq] at h; subst h; exact List.prefix_refl _)
    | (rename_i ih; exact List.IsPrefix.trans (by simp [String.toList_push]) (ih s h))
    | (rename_i ih; exact List.IsPrefix.trans (by simp [String.toList_append]) (ih s h))

/-- A byte below `0x80` is a one-byte character. -/
theorem utf8EncodeChar_ascii (c : UInt8) (hc : c < 128) :
    String.utf8EncodeChar (Char.ofNat c.toNat) = [c] := by
  revert hc
  exact u8_all (P := fun c => c < 128 → String.utf8EncodeChar (Char.ofNat c.toNat) = [c])
    (by decide +kernel) c

/-- A leading ASCII byte decodes on its own. -/
theorem fromUTF8?_ascii_cons (c : UInt8) (hc : c < 128) (a : ByteArray) :
    String.fromUTF8? ([c].toByteArray ++ a) =
      (String.fromUTF8? a).map (fun s => String.ofList [Char.ofNat c.toNat] ++ s) := by
  have hch : [Char.ofNat c.toNat].utf8Encode = [c].toByteArray := by
    rw [List.utf8Encode_singleton, utf8EncodeChar_ascii c hc]
  rw [← hch]
  unfold String.fromUTF8?
  by_cases h : a.IsValidUTF8
  · rw [dite_eq_left (ByteArray.isValidUTF8_utf8Encode_singleton_append_iff.mpr h), dite_eq_left h]
    simp only [Option.map_some, Option.some.injEq]
    apply String.toByteArray_inj.mp
    simp
  · rw [dite_eq_right (fun h' => h (ByteArray.isValidUTF8_utf8Encode_singleton_append_iff.mp h')),
      dite_eq_right h]
    rfl

/-- A string whose UTF-8 starts with a byte `≥ 0x80` has a character `≥ 0x80`. -/
theorem fromUTF8?_high (a : ByteArray) (s : String) (h : String.fromUTF8? a = some s)
    (ha : 0 < a.size) (hh : (128 : UInt8) ≤ a[0]) : ∃ ch ∈ s.toList, 128 ≤ ch.toNat := by
  unfold String.fromUTF8? at h
  split at h
  · rename_i hv
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨l, hl⟩ := id hv
    have hs : String.fromUTF8 a hv = String.ofList l := by
      apply String.toByteArray_inj.mp; simp [hl]
    rw [hs, String.toList_ofList]
    match l with
    | [] => subst hl; simp at ha
    | ch :: l' =>
      refine ⟨ch, List.mem_cons_self, ?_⟩
      apply Classical.byContradiction
      intro hlt
      have hv7 : ch.val.toNat ≤ 127 := by
        have : ch.toNat = ch.val.toNat := rfl
        omega
      have h1 : ch.utf8Size = 1 := by
        rw [Char.utf8Size]
        have : ch.val ≤ 0x7f := by rw [UInt32.le_iff_toNat_le]; simpa using hv7
        simp [this]
      have h0 : a[0] = ch.val.toUInt8 := by
        simp only [hl, List.utf8Encode, List.flatMap_cons, String.utf8EncodeChar_eq_singleton h1]
        simp [ByteArray.getElem_eq_getElem_data]
      rw [h0, UInt8.le_iff_toNat_le, UInt32.toNat_toUInt8] at hh
      simp at hh
      omega
  · simp at h

section run
variable (h64 : System.Platform.numBits = 64) (B : ByteArray) (hB : B.size < 2 ^ 63)
include h64 hB

/-- A raw run goes on past a byte other than a backslash. -/
theorem runEnd_step (n : Nat) (hn : n < B.size) (hc : B[n] ≠ 92) :
    ConLeche.Frontend.runEnd B (USize.ofNat n) = ConLeche.Frontend.runEnd B (USize.ofNat (n + 1)) := by
  have hu := usize_toNat_eq B h64 (by omega)
  have hn' := usz h64 n (by omega)
  have h1 : USize.ofNat n < B.usize := USize.lt_iff_toNat_lt.mpr (by omega)
  rw [ConLeche.Frontend.runEnd]
  have hc' : ¬ (B.uget (USize.ofNat n) (usizeInBounds B _ h1) == 92) = true := by
    simpa [uget_eq', hn'] using hc
  simp only [h1, dite_true, hc', Bool.false_eq_true, ite_false, uofs]

/-- A raw run ends at a backslash. -/
theorem runEnd_stop (n : Nat) (hn : n < B.size) (hc : B[n] = 92) :
    ConLeche.Frontend.runEnd B (USize.ofNat n) = USize.ofNat n := by
  have hu := usize_toNat_eq B h64 (by omega)
  have hn' := usz h64 n (by omega)
  have h1 : USize.ofNat n < B.usize := USize.lt_iff_toNat_lt.mpr (by omega)
  rw [ConLeche.Frontend.runEnd]
  have hc' : (B.uget (USize.ofNat n) (usizeInBounds B _ h1) == 92) = true := by
    simpa [uget_eq', hn'] using hc
  simp only [h1, dite_true, hc', ite_true]

/-- A raw run ends at the end of the body. -/
theorem runEnd_end (n : Nat) (hn : B.size ≤ n) (hn2 : n < 2 ^ 64) :
    ConLeche.Frontend.runEnd B (USize.ofNat n) = USize.ofNat n := by
  have hu := usize_toNat_eq B h64 (by omega)
  have hn' := usz h64 n hn2
  have h1 : ¬ USize.ofNat n < B.usize := fun h => by rw [USize.lt_iff_toNat_lt] at h; omega
  rw [ConLeche.Frontend.runEnd]
  simp only [h1, dite_false]

/-- A raw ASCII byte other than a backslash is a character on its own. -/
theorem unescapeGo_ascii (n : Nat) (hn : n < B.size) (hc : B[n] ≠ 92) (ha : B[n] < 128)
    (acc : String) :
    ConLeche.Frontend.unescapeGo B (USize.ofNat n) acc =
      ConLeche.Frontend.unescapeGo B (USize.ofNat (n + 1)) (acc.push (Char.ofNat B[n].toNat)) := by
  rw [unescapeGo_run h64 B hB n hn hc acc]
  have hr := runEnd_spec h64 B hB (USize.ofNat (n + 1)) (by rw [usz h64 _ (by omega)]; omega)
  rw [usz h64 _ (by omega)] at hr
  have hsplit : B.extract n (ConLeche.Frontend.runEnd B (USize.ofNat (n + 1))).toNat =
      [B[n]].toByteArray ++ B.extract (n + 1) (ConLeche.Frontend.runEnd B (USize.ofNat (n + 1))).toNat := by
    rw [ByteArray.extract_eq_extract_append_extract (n + 1) (by omega) hr.1, ByteArray.extract_add_one (a := B) (i := n) (by omega)]
  rw [hsplit, fromUTF8?_ascii_cons _ ha]
  have hlast : ConLeche.Frontend.runEnd B (USize.ofNat (n + 1)) = USize.ofNat (n + 1) →
      String.fromUTF8? (B.extract (n + 1) (ConLeche.Frontend.runEnd B (USize.ofNat (n + 1))).toNat) = some "" := by
    intro hR
    rw [hR, usz h64 _ (by omega), ByteArray.extract_same]
    simp [String.fromUTF8?]; apply String.toByteArray_inj.mp; simp
  by_cases h1 : n + 1 < B.size
  · by_cases hc1 : B[n + 1] = 92
    · have hR := runEnd_stop h64 B hB (n + 1) h1 hc1
      rw [hlast hR, hR]
      simp only [Option.map_some]
      congr 1
      apply String.toList_injective
      simp [String.toList_push]
    · rw [unescapeGo_run h64 B hB (n + 1) h1 hc1, ← runEnd_step h64 B hB (n + 1) h1 hc1]
      cases String.fromUTF8? (B.extract (n + 1) (ConLeche.Frontend.runEnd B (USize.ofNat (n + 1))).toNat) with
      | none => rfl
      | some str =>
        simp only [Option.map_some]
        congr 1
        apply String.toList_injective
        simp [String.toList_push]
  · have hR := runEnd_end h64 B hB (n + 1) (by omega) (by omega)
    rw [hlast hR, hR]
    simp only [Option.map_some]
    congr 1
    apply String.toList_injective
    simp [String.toList_push]

/-- A raw byte `≥ 0x80` starts a character `≥ 0x80`, or the body does not decode. -/
theorem unescapeGo_high (n : Nat) (hn : n < B.size) (ha : 128 ≤ B[n]) (acc s : String)
    (h : ConLeche.Frontend.unescapeGo B (USize.ofNat n) acc = .ok s) :
    ∃ ch ∈ s.toList, 128 ≤ ch.toNat := by
  have hc : B[n] ≠ 92 := fun h' => by rw [h'] at ha; exact absurd ha (by decide)
  rw [unescapeGo_run h64 B hB n hn hc acc] at h
  have hr := runEnd_spec h64 B hB (USize.ofNat (n + 1)) (by rw [usz h64 _ (by omega)]; omega)
  rw [usz h64 _ (by omega)] at hr
  cases hF : String.fromUTF8? (B.extract n (ConLeche.Frontend.runEnd B (USize.ofNat (n + 1))).toNat) with
  | none => rw [hF] at h; simp at h
  | some str =>
    rw [hF] at h
    obtain ⟨ch, hch, h128⟩ := fromUTF8?_high _ str hF (by rw [ByteArray.size_extract]; omega)
      (by rw [ByteArray.getElem_extract]; simpa using ha)
    obtain ⟨t, ht⟩ := unescapeGo_prefix _ _ _ _ h
    refine ⟨ch, ?_, h128⟩
    rw [← ht]
    simp [String.toList_append, hch]

end run

/-! ## One step of the walk, at a body position -/

theorem charOfNat_toNat (n : Nat) (h : n.isValidChar) : (Char.ofNat n).toNat = n := by
  simp [Char.ofNat, h, Char.ofNatAux, Char.toNat]

section step
variable (h64 : System.Platform.numBits = 64) (b : ByteArray) (hsize : b.size < 2 ^ 63) (s e : Word)
    (hse : s.toNat ≤ e.toNat) (he : e.toNat ≤ b.size)
include h64 hsize hse he

/-- The byte at body position `n`. -/
theorem byteE_body (n : Nat) (hn : n < e.toNat - s.toNat) :
    byteE b.data e (pw s n) = ((b.extract s.toNat e.toNat)[n]'(by rw [body_size b s e he]; omega)).toUInt64 := by
  rw [byteAt_eq h64 b hsize s e hse he n (by omega)]
  have hu := body_usize h64 b hsize s e hse he
  have hn' := usz h64 n (by omega)
  have h1 : USize.ofNat n < (b.extract s.toNat e.toNat).usize := USize.lt_iff_toNat_lt.mpr (by omega)
  unfold byteAt
  simp only [h1, dite_true, uget_eq', hn']

/-- `esc_next` at a backslash: con-leche's escape (`escCL`), when it is a character below `0x80`;
otherwise con-leche's escape fails or is a character `≥ 0x80`. -/
theorem escNext_bs (n : Nat) (hn : n < e.toNat - s.toNat) (hc : byteE b.data e (pw s n) = 92) :
    ((escNextN b.data e (pw s n)).1 ≠ 256 → ∃ k, 1 ≤ k ∧ k ≤ 6 ∧
        (escNextN b.data e (pw s n)).2 = pw s (n + k) ∧ (escNextN b.data e (pw s n)).1.toNat < 128 ∧
        escCL (b.extract s.toNat e.toNat) (USize.ofNat n) =
          .ok (Char.ofNat (escNextN b.data e (pw s n)).1.toNat, USize.ofNat (n + k))) ∧
    ((escNextN b.data e (pw s n)).1 = 256 → ∀ ch j',
        escCL (b.extract s.toNat e.toNat) (USize.ofNat n) = .ok (ch, j') → 128 ≤ ch.toNat) := by
  have hlU : ∀ k, k ≤ 16 → 0 < k → USize.ofNat n < USize.ofNat (n + k) := fun k hk hk0 =>
    USize.lt_iff_toNat_lt.mpr (by rw [usz h64 _ (by omega), usz h64 _ (by omega)]; omega)
  have hU2 := hlU 2 (by omega) (by omega)
  have hU6 := hlU 6 (by omega) (by omega)
  have h10 : ¬ (1 : Word) = 0 := by decide
  unfold escNextN escCL ConLeche.Frontend.escChar
  rw [ite_eq_right (show ¬ byteE b.data e (pw s n) ≠ 92 from fun h => h hc)]
  dsimp only
  simp only [uofs, pw_add1, pw_add2, pw_add6, Nat.add_assoc, Nat.reduceAdd,
    byteAt_eq h64 b hsize s e hse he (n + 1) (by omega),
    hex4_eq h64 b hsize s e hse he (n + 2) (by omega)]
  generalize byteAt (b.extract s.toNat e.toNat) (USize.ofNat (n + 1)) = d
  have hb4 := hex4_lt (b.extract s.toNat e.toNat) (USize.ofNat (n + 2))
  generalize ConLeche.Frontend.hex4 (b.extract s.toNat e.toNat) (USize.ofNat (n + 2)) = H4 at hb4 ⊢
  simp only [ne_eq, u8eq, u8beq, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, UInt64.reduceToNat,
    UInt8.reduceToNat]
  have hd := d.toNat_lt
  by_cases h117 : d.toNat = 117
  · simp only [h117, ite_true, Nat.reduceEqDiff, or_self, ite_false, not_true_eq_false]
    rcases H4 with _ | u
    · simp [optW]
    have hu4 := hb4 u rfl
    have hU : (UInt64.ofNat u).toNat = u := UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
    simp only [optW, h10, false_or, UInt64.le_iff_toNat_le (b := UInt64.ofNat u), hU,
      UInt64.reduceToNat]
    by_cases h128 : 128 ≤ u
    · simp only [h128, ite_true, true_implies, not_true_eq_false, false_implies, true_and]
      intro ch j' h
      by_cases hv1 : u < 55296 ∨ 57344 ≤ u
      · simp only [hv1, ite_true, hU6, Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.1, charOfNat_toNat u (by unfold Nat.isValidChar; omega)]; exact h128
      simp only [hv1, ite_false] at h
      split at h
      · simp at h
      split at h
      · split at h
        · simp at h
        · split at h
          · split at h
            · simp only [Except.ok.injEq, Prod.mk.injEq] at h
              rw [← h.1, charOfNat_toNat _ (by unfold Nat.isValidChar; omega)]; omega
            · simp at h
          · simp at h
      · simp at h
    · simp only [h128, ite_false]
      have hv1 : u < 55296 := by omega
      refine ⟨fun _ => ⟨6, by omega, by omega, rfl, by omega, ?_⟩, fun h => ?_⟩
      · simp only [show u < 55296 ∨ 57344 ≤ u from Or.inl hv1, ite_true, hU6, hU]
      · exfalso; have := congrArg UInt64.toNat h; rw [hU] at this; simp at this; omega
  · simp only [h117, ite_false]
    have w : ∀ (x : UInt8) (k : Nat), x.toNat = k → k < 256 → x.toUInt64 = UInt64.ofNat k :=
      fun x k h hk => UInt64.toNat_inj.mp (by simp [h]; omega)
    have ok2 : ∀ v : Nat, v < 128 → ¬ (UInt64.ofNat v = 256) := fun v hv h => by
      have := congrArg UInt64.toNat h; simp at this; omega
    have hv : ∀ v : Nat, v < 128 → (UInt64.ofNat v).toNat = v := fun v hv =>
      UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
    by_cases h1 : d.toNat = 34 ∨ d.toNat = 92 ∨ d.toNat = 47
    · simp only [h1, ite_true]
      rw [w d d.toNat rfl hd]
      refine ⟨fun _ => ⟨2, by omega, by omega, rfl, ?_, ?_⟩, fun h => ?_⟩
      · rw [hv _ (by omega)]; omega
      · rw [hv _ (by omega)]
        rcases h1 with h | h | h <;>
          simp only [h, ite_true, ite_false, Nat.reduceEqDiff, hU2]
      · exfalso; exact ok2 _ (by omega) h
    simp only [h1, ite_false]
    obtain ⟨h1a, h1b, h1c⟩ : d.toNat ≠ 34 ∧ d.toNat ≠ 92 ∧ d.toNat ≠ 47 := by omega
    simp only [h1a, h1b, h1c, ite_false]
    by_cases h98 : d.toNat = 98
    · simp only [h98, ite_true, Nat.reduceEqDiff, ite_false]
      exact ⟨fun _ => ⟨2, by omega, by omega, rfl, by decide, by simp only [hU2, ite_true]; rfl⟩,
        fun h => absurd h (by decide)⟩
    simp only [h98, ite_false]
    by_cases h102 : d.toNat = 102
    · simp only [h102, ite_true, Nat.reduceEqDiff, ite_false]
      exact ⟨fun _ => ⟨2, by omega, by omega, rfl, by decide, by simp only [hU2, ite_true]; rfl⟩,
        fun h => absurd h (by decide)⟩
    simp only [h102, ite_false]
    by_cases h110 : d.toNat = 110
    · simp only [h110, ite_true, Nat.reduceEqDiff, ite_false]
      exact ⟨fun _ => ⟨2, by omega, by omega, rfl, by decide, by simp only [hU2, ite_true]; rfl⟩,
        fun h => absurd h (by decide)⟩
    simp only [h110, ite_false]
    by_cases h114 : d.toNat = 114
    · simp only [h114, ite_true, Nat.reduceEqDiff, ite_false]
      exact ⟨fun _ => ⟨2, by omega, by omega, rfl, by decide, by simp only [hU2, ite_true]; rfl⟩,
        fun h => absurd h (by decide)⟩
    simp only [h114, ite_false]
    by_cases h116 : d.toNat = 116
    · simp only [h116, ite_true]
      exact ⟨fun _ => ⟨2, by omega, by omega, rfl, by decide, by simp only [hU2, ite_true]; rfl⟩,
        fun h => absurd h (by decide)⟩
    simp only [h116, ite_false, not_false_eq_true, ite_true]
    simp

/-- One step of the walk that yields a character: con-leche's decoding takes the same character
and goes on where the walk does. -/
theorem escNext_ok (n : Nat) (hn : n < e.toNat - s.toNat) (h : (escNextN b.data e (pw s n)).1 ≠ 256) :
    ∃ k, 1 ≤ k ∧ k ≤ 6 ∧ (escNextN b.data e (pw s n)).2 = pw s (n + k) ∧
      (escNextN b.data e (pw s n)).1.toNat < 128 ∧ ∀ acc,
        ConLeche.Frontend.unescapeGo (b.extract s.toNat e.toNat) (USize.ofNat n) acc =
          ConLeche.Frontend.unescapeGo (b.extract s.toNat e.toNat) (USize.ofNat (n + k))
            (acc.push (Char.ofNat (escNextN b.data e (pw s n)).1.toNat)) := by
  have hBs := body_size b s e he
  have hbe := byteE_body h64 b hsize s e hse he n hn
  by_cases hc : byteE b.data e (pw s n) = 92
  · obtain ⟨k, hk1, hk6, h2, h1, hcl⟩ := (escNext_bs h64 b hsize s e hse he n hn hc).1 h
    refine ⟨k, hk1, hk6, h2, h1, fun acc => ?_⟩
    have hc' : (b.extract s.toNat e.toNat)[n]'(by omega) = 92 := by
      rw [hbe] at hc; exact (u8eq _ _).mp hc |> fun h => UInt8.toNat_inj.mp (by simpa using h)
    rw [unescapeGo_esc h64 _ (by omega) n (by omega) hc' acc, hcl]
  · have hlt : ¬ 128 ≤ byteE b.data e (pw s n) := fun h' => h (by unfold escNextN; simp [hc, h'])
    have hE : escNextN b.data e (pw s n) = (byteE b.data e (pw s n), pw s n + 1) := by
      unfold escNextN; simp [hc, hlt]
    rw [hE] at h ⊢
    refine ⟨1, by omega, by omega, pw_add1 s n, ?_, fun acc => ?_⟩
    · rw [UInt64.not_le, UInt64.lt_iff_toNat_lt] at hlt; simpa using hlt
    · rw [hbe] at hc hlt
      have hc' : (b.extract s.toNat e.toNat)[n]'(by omega) ≠ 92 := fun h' => hc (by rw [h']; rfl)
      have ha : (b.extract s.toNat e.toNat)[n]'(by omega) < 128 := by
        rw [UInt64.not_le, UInt64.lt_iff_toNat_lt] at hlt
        rw [UInt8.lt_iff_toNat_lt]; simpa using hlt
      rw [unescapeGo_ascii h64 _ (by omega) n (by omega) hc' ha acc, hbe]
      simp

/-- A step of the walk that fails: what con-leche decodes, if anything, has a character
`≥ 0x80`. -/
theorem escNext_bad (n : Nat) (hn : n < e.toNat - s.toNat) (h : (escNextN b.data e (pw s n)).1 = 256)
    (acc str : String)
    (hG : ConLeche.Frontend.unescapeGo (b.extract s.toNat e.toNat) (USize.ofNat n) acc = .ok str) :
    ∃ ch ∈ str.toList, 128 ≤ ch.toNat := by
  have hBs := body_size b s e he
  have hbe := byteE_body h64 b hsize s e hse he n hn
  by_cases hc : byteE b.data e (pw s n) = 92
  · have hc' : (b.extract s.toNat e.toNat)[n]'(by omega) = 92 := by
      rw [hbe] at hc; exact (u8eq _ _).mp hc |> fun h => UInt8.toNat_inj.mp (by simpa using h)
    rw [unescapeGo_esc h64 _ (by omega) n (by omega) hc' acc] at hG
    cases hE : escCL (b.extract s.toNat e.toNat) (USize.ofNat n) with
    | error t => rw [hE] at hG; simp at hG
    | ok p =>
      obtain ⟨ch, j'⟩ := p
      rw [hE] at hG
      have h128 := (escNext_bs h64 b hsize s e hse he n hn hc).2 h ch j' hE
      obtain ⟨t, ht⟩ := unescapeGo_prefix _ _ _ _ hG
      exact ⟨ch, by rw [← ht]; simp [String.toList_push], h128⟩
  · have hh : 128 ≤ byteE b.data e (pw s n) := by
      apply Classical.byContradiction; intro hlt
      have hE : escNextN b.data e (pw s n) = (byteE b.data e (pw s n), pw s n + 1) := by
        unfold escNextN; simp [hc, hlt]
      rw [hE] at h; simp only at h; rw [h] at hlt; exact hlt (by decide)
    rw [hbe, UInt64.le_iff_toNat_le] at hh
    exact unescapeGo_high h64 _ (by omega) n (by omega)
      (by rw [UInt8.le_iff_toNat_le]; simpa using hh) acc str hG



end step

/-! ## `esc_eq` -/

theorem ESCW_ascii : ∀ c ∈ ESCW, c < 128 := by
  intro c hc
  have h : ESCW.all (fun c => decide (c < 128)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h c hc)

theorem escLit_toList (o n : Nat) :
    (escLit o n).toList = ((ESCW.drop o).take n).map fun c => Char.ofNat c.toNat := by
  simp [escLit]

theorem escLit_length (o n : Nat) (h : o + n ≤ 438) : (escLit o n).toList.length = n := by
  rw [escLit_toList]; simp [ESCW_length]; omega

theorem escLit_ascii (o n : Nat) : ∀ ch ∈ (escLit o n).toList, ch.toNat < 128 := by
  intro ch hch
  rw [escLit_toList] at hch
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hch
  have := ESCW_ascii c (List.mem_of_mem_drop (List.mem_of_mem_take hc))
  rw [charOfNat_toNat _ (by unfold Nat.isValidChar; rw [UInt8.lt_iff_toNat_lt] at this; simp at this; omega)]
  rw [UInt8.lt_iff_toNat_lt] at this; simpa using this

theorem escLit_succ (o k : Nat) (h : o + k < 438) :
    (escLit o (k + 1)).toList =
      (escLit o k).toList ++ [Char.ofNat (ESCW[o + k]'(by rw [ESCW_length]; omega)).toNat] := by
  rw [escLit_toList, escLit_toList, List.take_add_one]
  simp [List.getElem?_drop, List.getElem?_eq_getElem (show o + k < ESCW.length by rw [ESCW_length]; omega)]

theorem escLit_take (o n k : Nat) (hk : k ≤ n) :
    (escLit o n).toList.take k = (escLit o k).toList := by
  rw [escLit_toList, escLit_toList, ← List.map_take, List.take_take, Nat.min_eq_left hk]

/-- `1` if `x` is the text `lit`, else `0`. -/
def eqCode (x : Except ErrTag String) (lit : String) : Word :=
  match x with
  | .ok str => if str = lit then 1 else 0
  | .error _ => 0

theorem eqCode_zero (x : Except ErrTag String) (lit : String) (h : ∀ str, x = .ok str → str ≠ lit) :
    eqCode x lit = 0 := by
  cases x with
  | error => rfl
  | ok str => simp [eqCode, h str rfl]

section eq
variable (h64 : System.Platform.numBits = 64) (b : ByteArray) (hsize : b.size < 2 ^ 63) (s e : Word)
    (hse : s.toNat ≤ e.toNat) (he : e.toNat ≤ b.size) (o n : Nat) (hon : o + n ≤ 438)
include h64 hsize hse he hon

/-- The walk's model from body position `m`, `k` characters matched (the accumulator `acc`):
con-leche's decoding from `m` onto `acc` is the slice. -/
theorem escEqW_main (m : Nat) (hm : m ≤ e.toNat - s.toNat + 6) (k : Nat) (hk : k ≤ n) (acc : String)
    (hacc : acc.toList = (escLit o k).toList) :
    escEqW b.data e (UInt64.ofNat o) (UInt64.ofNat n) (pw s m) (UInt64.ofNat k) =
      eqCode (ConLeche.Frontend.unescapeGo (b.extract s.toNat e.toNat) (USize.ofNat m) acc) (escLit o n) := by
  induction hd : e.toNat - s.toNat + 6 - m using Nat.strongRecOn generalizing m k acc with
  | _ d ih =>
  have hBs := body_size b s e he
  have hu := body_usize h64 b hsize s e hse he
  have hp0 := pw_toNat s m (by omega)
  have hk' : (UInt64.ofNat k).toNat = k := UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  have hn' : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  have ho' : (UInt64.ofNat o).toNat = o := UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  have hlen := escLit_length o n hon
  by_cases hme : m < e.toNat - s.toNat
  · have hj : pw s m < e := by rw [UInt64.lt_iff_toNat_lt, hp0]; omega
    rw [escEqW, ite_eq_left hj]
    by_cases h256 : (escNextN b.data e (pw s m)).1 = 256
    · rw [ite_eq_left h256, eqCode_zero]
      intro str hG hs
      obtain ⟨ch, hch, h128⟩ := escNext_bad h64 b hsize s e hse he m hme h256 acc _ hG
      have := escLit_ascii o n ch (hs ▸ hch); omega
    rw [ite_eq_right h256]
    obtain ⟨j, hj1, hj6, h2, h1, hG⟩ := escNext_ok h64 b hsize s e hse he m hme h256
    have hadv : ¬ (escNextN b.data e (pw s m)).2 ≤ pw s m := by
      rw [h2, UInt64.le_iff_toNat_le, hp0, pw_toNat s _ (by omega)]; omega
    rw [ite_eq_right hadv, hG acc]
    generalize hc : (escNextN b.data e (pw s m)).1 = c at h1 h2 ⊢
    have hpre : ∀ str, ConLeche.Frontend.unescapeGo (b.extract s.toNat e.toNat) (USize.ofNat (m + j))
        (acc.push (Char.ofNat c.toNat)) = .ok str →
        acc.toList ++ [Char.ofNat c.toNat] <+: str.toList := fun str h' => by
      have := unescapeGo_prefix _ _ _ _ h'; simpa [String.toList_push] using this
    by_cases hnk : UInt64.ofNat n ≤ UInt64.ofNat k
    · rw [ite_eq_left hnk, eqCode_zero]
      intro str hG' hs
      subst hs
      have hp := (hpre _ hG').length_le
      rw [UInt64.le_iff_toNat_le, hn', hk'] at hnk
      simp [hacc, escLit_length o k (by omega), hlen] at hp
      omega
    rw [ite_eq_right hnk]
    rw [UInt64.le_iff_toNat_le, hn', hk'] at hnk
    have hok : (UInt64.ofNat o + UInt64.ofNat k).toNat = o + k := by
      rw [UInt64.toNat_add, ho', hk']; omega
    have hget : ESCW.getD (UInt64.ofNat o + UInt64.ofNat k).toNat 0 = ESCW[o + k]'(by rw [ESCW_length]; omega) := by
      rw [hok]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show o + k < ESCW.length by rw [ESCW_length]; omega)]
    rw [hget]
    have hck : c.toNat < 128 := h1
    by_cases hne : c ≠ (ESCW[o + k]'(by rw [ESCW_length]; omega)).toUInt64
    · rw [ite_eq_left hne, eqCode_zero]
      intro str hG' hs
      subst hs
      have hP := List.prefix_iff_eq_take.mp (hpre _ hG')
      rw [show (acc.toList ++ [Char.ofNat c.toNat]).length = k + 1 by
          simp [hacc, escLit_length o k (by omega)], escLit_take o n (k + 1) (by omega),
        escLit_succ o k (by omega), hacc] at hP
      have h3 := List.append_cancel_left hP
      simp only [List.cons.injEq, and_true] at h3
      have hx := congrArg Char.toNat h3
      have hE := (ESCW[o + k]'(by rw [ESCW_length]; omega)).toNat_lt
      rw [charOfNat_toNat _ (by unfold Nat.isValidChar; omega),
        charOfNat_toNat _ (by unfold Nat.isValidChar; omega)] at hx
      apply hne
      apply UInt64.toNat_inj.mp
      simp [hx]
    rw [ite_eq_right hne]
    simp only [Decidable.not_not] at hne
    have hk1 : UInt64.ofNat k + 1 = UInt64.ofNat (k + 1) := by simp [UInt64.ofNat_add]
    rw [h2, hk1]
    apply ih _ (by omega) (m + j) (by omega) (k + 1) (by omega) _ ?_ rfl
    rw [String.toList_push, hacc, escLit_succ o k (by omega), hne]
    simp
  · -- the end of the body
    have hj : ¬ pw s m < e := by rw [UInt64.lt_iff_toNat_lt, hp0]; omega
    rw [escEqW, ite_eq_right hj]
    have h1 : ¬ USize.ofNat m < (b.extract s.toNat e.toNat).usize := fun h => by
      rw [USize.lt_iff_toNat_lt, usz h64 m (by omega), hu] at h; omega
    rw [unescapeGo_end _ _ h1]
    by_cases hkn : k = n
    · subst hkn
      rw [ite_eq_left rfl]
      simp [eqCode, String.toList_injective hacc]
    · rw [ite_eq_right (fun h => hkn (by have := congrArg UInt64.toNat h; rwa [hk', hn'] at this)), eqCode_zero]
      intro str h hs
      subst hs
      have := congrArg (fun x => x.toList.length) (Except.ok.inj h)
      simp only [hacc, escLit_length o k (by omega), hlen] at this
      exact hkn this

end eq

/-- **`esc_eq`'s model is `escEqN`.** -/
theorem escEqW_eq (h64 : System.Platform.numBits = 64) (b : Array UInt8) (hsize : b.size < 2 ^ 63)
    (j e o n : Word) (hje : j.toNat ≤ e.toNat) (he : e.toNat ≤ b.size) (hon : o.toNat + n.toNat ≤ 438) :
    escEqW b e o n j 0 = UInt64.ofNat (escEqN b j.toNat e.toNat o.toNat n.toNat) := by
  have h := escEqW_main h64 (ByteArray.mk b) hsize j e hje he o.toNat n.toNat hon 0 (by omega) 0
    (by omega) "" (by simp [escLit])
  simp only [UInt64.ofNat_toNat, pw, Nat.add_zero, show (UInt64.ofNat 0 : Word) = 0 from rfl] at h
  rw [h, escEqN, decN]
  change eqCode (ConLeche.Frontend.unescapeGo _ 0 "") _ = _
  cases ConLeche.Frontend.unescapeGo ((ByteArray.mk b).extract j.toNat e.toNat) 0 "" with
  | error => rfl
  | ok str => simp only [eqCode]; split <;> rfl

/-! ## `esc_digits` -/

/-- `1` if `x` is a non-empty string of decimal digits, else `0`. -/
def digCode (x : Except ErrTag String) : Word :=
  match x with
  | .ok str => if (decimalValue? str).isSome then 1 else 0
  | .error _ => 0

theorem isDigit_iff (ch : Char) : ch.isDigit = true ↔ 48 ≤ ch.toNat ∧ ch.toNat ≤ 57 := by
  have : ch.toNat = ch.val.toNat := rfl
  rw [this]
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le]
  rfl

theorem decimalValue?_isSome (str : String) :
    (decimalValue? str).isSome = true ↔ str.toList ≠ [] ∧ ∀ ch ∈ str.toList, ch.isDigit = true := by
  unfold decimalValue?
  by_cases h : (!str.isEmpty && str.all Char.isDigit) = true
  · rw [ite_eq_left h]
    simp only [Bool.and_eq_true, Bool.not_eq_true', String.isEmpty_eq_false_iff, String.all_bool_eq,
      List.all_eq_true] at h
    simp only [Option.isSome_some, true_iff]
    exact ⟨fun h' => h.1 (String.toList_injective (by simpa using h')), h.2⟩
  · rw [ite_eq_right h]
    simp only [Bool.and_eq_true, Bool.not_eq_true', String.isEmpty_eq_false_iff, String.all_bool_eq,
      List.all_eq_true, not_and] at h
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
    intro h1 h2
    exact h (fun h' => h1 (by rw [h']; rfl)) h2

theorem digCode_zero (x : Except ErrTag String)
    (h : ∀ str, x = .ok str → ∃ ch ∈ str.toList, ch.isDigit = false) : digCode x = 0 := by
  cases x with
  | error => rfl
  | ok str =>
    obtain ⟨ch, hch, hd⟩ := h str rfl
    have : ¬ (decimalValue? str).isSome = true := fun h' => by
      have := ((decimalValue?_isSome str).mp h').2 ch hch; simp_all
    simp [digCode, this]

section dig
variable (h64 : System.Platform.numBits = 64) (b : ByteArray) (hsize : b.size < 2 ^ 63) (s e : Word)
    (hse : s.toNat ≤ e.toNat) (he : e.toNat ≤ b.size)
include h64 hsize hse he

/-- The walk's model from body position `m`, the accumulator `acc` decimal digits (`k`: it is not
empty). -/
theorem escDigW_main (m : Nat) (hm : m ≤ e.toNat - s.toNat + 6) (k : Nat) (acc : String)
    (hacc : ∀ ch ∈ acc.toList, ch.isDigit = true) (hk : (k = 1 ∧ acc.toList ≠ []) ∨ (k = 0 ∧ acc.toList = [])) :
    escDigW b.data e (pw s m) (UInt64.ofNat k) =
      digCode (ConLeche.Frontend.unescapeGo (b.extract s.toNat e.toNat) (USize.ofNat m) acc) := by
  induction hd : e.toNat - s.toNat + 6 - m using Nat.strongRecOn generalizing m k acc with
  | _ d ih =>
  have hBs := body_size b s e he
  have hu := body_usize h64 b hsize s e hse he
  have hp0 := pw_toNat s m (by omega)
  by_cases hme : m < e.toNat - s.toNat
  · have hj : pw s m < e := by rw [UInt64.lt_iff_toNat_lt, hp0]; omega
    rw [escDigW, ite_eq_left hj]
    by_cases h256 : (escNextN b.data e (pw s m)).1 = 256
    · rw [ite_eq_left h256, digCode_zero]
      intro str hG
      obtain ⟨ch, hch, h128⟩ := escNext_bad h64 b hsize s e hse he m hme h256 acc _ hG
      refine ⟨ch, hch, ?_⟩
      cases hc : ch.isDigit
      · rfl
      · have := (isDigit_iff ch).mp hc; omega
    rw [ite_eq_right h256]
    obtain ⟨j, hj1, hj6, h2, h1, hG⟩ := escNext_ok h64 b hsize s e hse he m hme h256
    have hadv : ¬ (escNextN b.data e (pw s m)).2 ≤ pw s m := by
      rw [h2, UInt64.le_iff_toNat_le, hp0, pw_toNat s _ (by omega)]; omega
    rw [ite_eq_right hadv, hG acc, h2]
    generalize hc : (escNextN b.data e (pw s m)).1 = c at h1 ⊢
    have hch : (Char.ofNat c.toNat).toNat = c.toNat :=
      charOfNat_toNat _ (by unfold Nat.isValidChar; omega)
    by_cases hnd : c < 48 ∨ 57 < c
    · rw [ite_eq_left hnd, digCode_zero]
      intro str hG'
      obtain ⟨t, ht⟩ := unescapeGo_prefix _ _ _ _ hG'
      refine ⟨Char.ofNat c.toNat, by rw [← ht]; simp [String.toList_push], ?_⟩
      cases hc' : (Char.ofNat c.toNat).isDigit
      · rfl
      · have := (isDigit_iff _).mp hc'
        rw [hch] at this
        rcases hnd with h | h <;> rw [UInt64.lt_iff_toNat_lt] at h <;> simp at h <;> omega
    rw [ite_eq_right hnd]
    apply ih _ (by omega) (m + j) (by omega) 1 _ ?_ (Or.inl ⟨rfl, by simp [String.toList_push]⟩) rfl
    intro ch hc'
    rw [String.toList_push, List.mem_append] at hc'
    rcases hc' with h | h
    · exact hacc ch h
    · simp only [List.mem_singleton] at h
      subst h
      rw [isDigit_iff, hch]
      simp only [not_or, UInt64.not_lt, UInt64.le_iff_toNat_le] at hnd
      simpa using hnd
  · -- the end of the body
    have hj : ¬ pw s m < e := by rw [UInt64.lt_iff_toNat_lt, hp0]; omega
    rw [escDigW, ite_eq_right hj]
    have h1 : ¬ USize.ofNat m < (b.extract s.toNat e.toNat).usize := fun h => by
      rw [USize.lt_iff_toNat_lt, usz h64 m (by omega), hu] at h; omega
    rw [unescapeGo_end _ _ h1]
    rcases hk with ⟨rfl, hne⟩ | ⟨rfl, he'⟩
    · have : (decimalValue? acc).isSome = true := (decimalValue?_isSome acc).mpr ⟨hne, hacc⟩
      simp [digCode, this]
    · have : ¬ (decimalValue? acc).isSome = true := fun h => ((decimalValue?_isSome acc).mp h).1 he'
      simp [digCode, this]

end dig

/-- **`esc_digits`'s model is `escDigitsN`.** -/
theorem escDigW_eq (h64 : System.Platform.numBits = 64) (b : Array UInt8) (hsize : b.size < 2 ^ 63)
    (j e : Word) (hje : j.toNat ≤ e.toNat) (he : e.toNat ≤ b.size) :
    escDigW b e j 0 = UInt64.ofNat (escDigitsN b j.toNat e.toNat) := by
  have h := escDigW_main h64 (ByteArray.mk b) hsize j e hje he 0 (by omega) 0 "" (by simp)
    (Or.inr ⟨rfl, rfl⟩)
  simp only [UInt64.ofNat_toNat, pw, Nat.add_zero, show (UInt64.ofNat 0 : Word) = 0 from rfl] at h
  rw [h, escDigitsN, decN]
  change digCode (ConLeche.Frontend.unescapeGo _ 0 "") = _
  cases ConLeche.Frontend.unescapeGo ((ByteArray.mk b).extract j.toNat e.toNat) 0 "" with
  | error => rfl
  | ok str => simp only [digCode]; split <;> rfl

/-! ## `esc_hex` -/

/-- A lowercase hexadecimal digit, as a code. -/
def HexN (n : Nat) : Prop := (48 ≤ n ∧ n ≤ 57) ∨ (97 ≤ n ∧ n ≤ 102)

instance (n : Nat) : Decidable (HexN n) := inferInstanceAs (Decidable (_ ∨ _))

theorem hexDigitValue?_isSome (c : UInt8) : (hexDigitValue? c).isSome = true ↔ HexN c.toNat := by
  revert c
  exact u8_all (P := fun c => (hexDigitValue? c).isSome = true ↔ HexN c.toNat) (by decide +kernel)

/-- `hexPairs?` succeeds iff every byte from `i` on is a lowercase hexadecimal digit and there is
an even number of them. -/
theorem hexPairs?_isSome (cs : ByteArray) (i : Nat) (r : ByteArray) (hi : i ≤ cs.size) :
    (hexPairs? cs i r).isSome = true ↔
      (∀ j (h : j < cs.size), i ≤ j → HexN cs[j].toNat) ∧ (cs.size - i) % 2 = 0 := by
  fun_induction hexPairs? cs i r with
  | case1 i r h hi' lo hlo hhi ih =>
    rw [ih (by omega)]
    have h1 := (hexDigitValue?_isSome cs[i]).mp (by rw [hhi]; rfl)
    have h2 := (hexDigitValue?_isSome cs[i+1]).mp (by rw [hlo]; rfl)
    constructor
    · rintro ⟨hall, hev⟩
      refine ⟨fun j hj hij => ?_, by omega⟩
      by_cases e0 : j = i
      · subst e0; exact h1
      by_cases e1 : j = i + 1
      · subst e1; exact h2
      exact hall j hj (by omega)
    · rintro ⟨hall, hev⟩
      exact ⟨fun j hj hij => hall j hj (by omega), by omega⟩
  | case2 i r h hxy =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
    intro hall _
    have h1 := hall i (by omega) (Nat.le_refl _)
    have h2 := hall (i + 1) h (by omega)
    rw [← hexDigitValue?_isSome, Option.isSome_iff_exists] at h1 h2
    obtain ⟨x, hx⟩ := h1
    obtain ⟨y, hy⟩ := h2
    exact hxy x y hx hy
  | case3 i r h h' =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_and]
    intro _; omega
  | case4 i r h h' =>
    simp only [Option.isSome_some, true_iff]
    exact ⟨fun j hj hij => by omega, by omega⟩

/-- A character at or above `0x80` encodes with a first byte at or above `0xC2`. -/
theorem utf8EncodeChar_head_high (ch : Char) (h : 128 ≤ ch.toNat) :
    ∃ x xs, String.utf8EncodeChar ch = x :: xs ∧ 0xC2 ≤ x.toNat := by
  have hle : Char.ofNat 128 ≤ ch := by
    show (Char.ofNat 128).val ≤ ch.val
    rw [UInt32.le_iff_toNat_le]; exact h
  have hl := String.utf8EncodeChar_le_utf8EncodeChar_iff.mpr hle
  have h128 : String.utf8EncodeChar (Char.ofNat 128) = [0xC2, 0x80] := by decide
  rw [h128] at hl
  cases hE : String.utf8EncodeChar ch with
  | nil =>
    have := String.length_utf8EncodeChar ch; rw [hE] at this
    have := Char.utf8Size_pos ch; simp at *
  | cons x xs =>
    refine ⟨x, xs, rfl, ?_⟩
    rw [hE] at hl
    apply Classical.byContradiction; intro hx
    apply hl
    apply List.Lex.rel
    show x < 0xC2
    rw [UInt8.lt_iff_toNat_lt]; simp; omega

/-- A character's UTF-8 bytes are all lowercase hexadecimal digits iff it is one (then it is one
byte). -/
theorem utf8EncodeChar_hex (ch : Char) :
    ((∀ x ∈ String.utf8EncodeChar ch, HexN x.toNat) ↔ HexN ch.toNat) ∧
      (HexN ch.toNat → (String.utf8EncodeChar ch).length = 1) := by
  by_cases h : ch.toNat < 128
  · have hs : ch.utf8Size = 1 := by
      unfold Char.utf8Size
      have : ch.val ≤ 127 := by
        rw [UInt32.le_iff_toNat_le]; simpa using (show ch.toNat ≤ 127 by omega)
      simp [this]
    rw [String.utf8EncodeChar_eq_singleton hs]
    have hn : (UInt8.ofNat ch.toNat).toNat = ch.toNat := by
      rw [UInt8.toNat_ofNat']; omega
    have h2 : ch.val.toUInt8 = UInt8.ofNat ch.toNat := by
      apply UInt8.toNat_inj.mp; rw [hn, UInt32.toNat_toUInt8]
      exact Nat.mod_eq_of_lt (by simpa using (show ch.toNat < 256 by omega))
    simp only [h2, List.mem_singleton, forall_eq, hn, List.length_singleton, implies_true, and_true]
  · obtain ⟨x, xs, hE, hx⟩ := utf8EncodeChar_head_high ch (by omega)
    rw [hE]
    simp only [List.mem_cons, forall_eq_or_imp]
    refine ⟨⟨fun h1 => ?_, fun h1 => ?_⟩, fun h1 => ?_⟩ <;>
      (first | (have h1 := h1.1) | skip) <;> unfold HexN at h1 <;> omega

/-- The UTF-8 encoding of a list of characters is all lowercase hexadecimal digits iff the list
is; then it has one byte per character. -/
theorem utf8Encode_hex (l : List Char) :
    ((∀ x ∈ l.utf8Encode.data.toList, HexN x.toNat) ↔ (∀ ch ∈ l, HexN ch.toNat)) ∧
      ((∀ ch ∈ l, HexN ch.toNat) → l.utf8Encode.size = l.length) := by
  induction l with
  | nil => simp [List.utf8Encode_eq_toByteArray]
  | cons ch l ih =>
    rw [List.utf8Encode_cons, List.utf8Encode_singleton]
    have hc := utf8EncodeChar_hex ch
    have hd : ∀ xs : List UInt8, xs.toByteArray.data.toList = xs := by
      intro xs; simp
    simp only [ByteArray.data_append, Array.toList_append, List.mem_append, List.mem_cons, hd,
      forall_eq_or_imp, ByteArray.size_append, List.length_cons]
    constructor
    · constructor
      · intro h
        exact ⟨hc.1.mp (fun x hx => h x (.inl hx)), ih.1.mp (fun x hx => h x (.inr hx))⟩
      · rintro ⟨h1, h2⟩ x hx
        rcases hx with hx | hx
        · exact hc.1.mpr h1 x hx
        · exact ih.1.mpr h2 x hx
    · rintro ⟨h1, h2⟩
      have := hc.2 h1
      rw [ih.2 h2]
      simp [ByteArray.size, this]
      omega

/-- **`hexValue?` on characters** (con-ron's `hex_value` reads code points, task #210): a string
denotes bytes iff its characters are lowercase hexadecimal digits, an even number of them. -/
theorem hexValue?_isSome (s : String) :
    (hexValue? s).isSome = true ↔ (∀ ch ∈ s.toList, HexN ch.toNat) ∧ s.toList.length % 2 = 0 := by
  unfold hexValue?
  rw [hexPairs?_isSome _ 0 _ (Nat.zero_le _), String.toUTF8_eq_toByteArray]
  have h := utf8Encode_hex s.toList
  simp only [String.utf8Encode_toList] at h
  constructor
  · rintro ⟨hall, hev⟩
    have hl : ∀ ch ∈ s.toList, HexN ch.toNat := h.1.mp (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      exact hall j (by simpa using hj) (Nat.zero_le _))
    refine ⟨hl, ?_⟩
    rw [← h.2 hl]; simpa using hev
  · rintro ⟨hl, hev⟩
    refine ⟨fun j hj _ => h.1.mpr hl _
      (Array.mem_toList_iff.mpr (Array.getElem_mem (xs := s.toByteArray.data) hj)), ?_⟩
    rw [h.2 hl]; simpa using hev

/-- `1` if `x` denotes bytes (`hexValue?`), else `0`. -/
def hexCode (x : Except ErrTag String) : Word :=
  match x with
  | .ok str => if (hexValue? str).isSome then 1 else 0
  | .error _ => 0

theorem hexCode_zero (x : Except ErrTag String)
    (h : ∀ str, x = .ok str → ∃ ch ∈ str.toList, ¬ HexN ch.toNat) : hexCode x = 0 := by
  cases x with
  | error => rfl
  | ok str =>
    obtain ⟨ch, hch, hd⟩ := h str rfl
    have : ¬ (hexValue? str).isSome = true := fun h' => hd (((hexValue?_isSome str).mp h').1 ch hch)
    simp [hexCode, this]

section hex
variable (h64 : System.Platform.numBits = 64) (b : ByteArray) (hsize : b.size < 2 ^ 63) (s e : Word)
    (hse : s.toNat ≤ e.toNat) (he : e.toNat ≤ b.size)
include h64 hsize hse he

/-- The walk's model from body position `m`, the accumulator `acc` lowercase hexadecimal digits
(`k`: the parity of their number). -/
theorem escHexW_main (m : Nat) (hm : m ≤ e.toNat - s.toNat + 6) (acc : String)
    (hacc : ∀ ch ∈ acc.toList, HexN ch.toNat) :
    escHexW b.data e (pw s m) (UInt64.ofNat (acc.toList.length % 2)) =
      hexCode (ConLeche.Frontend.unescapeGo (b.extract s.toNat e.toNat) (USize.ofNat m) acc) := by
  induction hd : e.toNat - s.toNat + 6 - m using Nat.strongRecOn generalizing m acc with
  | _ d ih =>
  have hBs := body_size b s e he
  have hu := body_usize h64 b hsize s e hse he
  have hp0 := pw_toNat s m (by omega)
  by_cases hme : m < e.toNat - s.toNat
  · have hj : pw s m < e := by rw [UInt64.lt_iff_toNat_lt, hp0]; omega
    rw [escHexW, ite_eq_left hj]
    by_cases h256 : (escNextN b.data e (pw s m)).1 = 256
    · rw [ite_eq_left h256, hexCode_zero]
      intro str hG
      obtain ⟨ch, hch, h128⟩ := escNext_bad h64 b hsize s e hse he m hme h256 acc _ hG
      exact ⟨ch, hch, by unfold HexN; omega⟩
    rw [ite_eq_right h256]
    obtain ⟨j, hj1, hj6, h2, h1, hG⟩ := escNext_ok h64 b hsize s e hse he m hme h256
    have hadv : ¬ (escNextN b.data e (pw s m)).2 ≤ pw s m := by
      rw [h2, UInt64.le_iff_toNat_le, hp0, pw_toNat s _ (by omega)]; omega
    rw [ite_eq_right hadv, hG acc, h2]
    generalize hc : (escNextN b.data e (pw s m)).1 = c at h1 ⊢
    have hch : (Char.ofNat c.toNat).toNat = c.toNat :=
      charOfNat_toNat _ (by unfold Nat.isValidChar; omega)
    by_cases hnd : c < 48 ∨ (57 < c ∧ c < 97) ∨ 102 < c
    · rw [ite_eq_left hnd, hexCode_zero]
      intro str hG'
      obtain ⟨t, ht⟩ := unescapeGo_prefix _ _ _ _ hG'
      refine ⟨Char.ofNat c.toNat, by rw [← ht]; simp [String.toList_push], ?_⟩
      rw [hch]; unfold HexN
      simp only [UInt64.lt_iff_toNat_lt] at hnd
      simp at hnd; omega
    rw [ite_eq_right hnd]
    have hpar : 1 - UInt64.ofNat (acc.toList.length % 2) =
        UInt64.ofNat ((acc.push (Char.ofNat c.toNat)).toList.length % 2) := by
      simp only [String.toList_push, List.length_append, List.length_singleton]
      rcases Nat.mod_two_eq_zero_or_one acc.toList.length with h | h <;>
        rw [h] <;> (rw [show (acc.toList.length + 1) % 2 = 1 - acc.toList.length % 2 by omega, h]) <;> rfl
    rw [hpar]
    apply ih _ (by omega) (m + j) (by omega) _ ?_ rfl
    intro ch hc'
    rw [String.toList_push, List.mem_append] at hc'
    rcases hc' with h | h
    · exact hacc ch h
    · simp only [List.mem_singleton] at h
      subst h
      rw [hch]; unfold HexN
      simp only [UInt64.lt_iff_toNat_lt] at hnd
      simp at hnd; omega
  · -- the end of the body
    have hj : ¬ pw s m < e := by rw [UInt64.lt_iff_toNat_lt, hp0]; omega
    rw [escHexW, ite_eq_right hj]
    have h1 : ¬ USize.ofNat m < (b.extract s.toNat e.toNat).usize := fun h => by
      rw [USize.lt_iff_toNat_lt, usz h64 m (by omega), hu] at h; omega
    rw [unescapeGo_end _ _ h1]
    simp only [hexCode]
    by_cases hev : acc.toList.length % 2 = 0
    · have : (hexValue? acc).isSome = true := (hexValue?_isSome acc).mpr ⟨hacc, hev⟩
      simp [hev, this]
    · have : ¬ (hexValue? acc).isSome = true := fun h => hev ((hexValue?_isSome acc).mp h).2
      have h1 : acc.toList.length % 2 = 1 := by omega
      simp [h1, this]

end hex

/-- **`esc_hex`'s model is `escHexN`.** -/
theorem escHexW_eq (h64 : System.Platform.numBits = 64) (b : Array UInt8) (hsize : b.size < 2 ^ 63)
    (j e : Word) (hje : j.toNat ≤ e.toNat) (he : e.toNat ≤ b.size) :
    escHexW b e j 0 = UInt64.ofNat (escHexN b j.toNat e.toNat) := by
  have h := escHexW_main h64 (ByteArray.mk b) hsize j e hje he 0 (by omega) "" (by simp)
  simp only [UInt64.ofNat_toNat, pw, Nat.add_zero, String.toList_empty, List.length_nil,
    Nat.zero_mod, show (UInt64.ofNat 0 : Word) = 0 from rfl] at h
  rw [h, escHexN, decN]
  change hexCode (ConLeche.Frontend.unescapeGo _ 0 "") = _
  cases ConLeche.Frontend.unescapeGo ((ByteArray.mk b).extract j.toNat e.toNat) 0 "" with
  | error => rfl
  | ok str => simp only [hexCode]; split <;> rfl

/-! ## `key_slow` -/

theorem escKeyLen_length : escKeyLen.length = 71 := rfl

/-- The spellings lie inside `ESCW`. -/
theorem escKey_bound : ∀ t, t < 71 → escKeyOff t + (escKeyLen.getD t 0).toNat ≤ 438 := by
  decide

theorem escKeyOff_succ (t : Nat) (ht : t < 71) :
    escKeyOff (t + 1) = escKeyOff t + (escKeyLen.getD t 0).toNat := by
  unfold escKeyOff
  rw [List.take_add_one, List.map_append, List.sum_append]
  simp [List.getElem?_eq_getElem (show t < escKeyLen.length by rw [escKeyLen_length]; exact ht)]

/-- The key with spelling `str`, as its constructor index. -/
theorem key_ofString_ctorIdx (str : String) :
    (Key.ofString str).ctorIdx =
      ((((List.range 71).map fun t => (escLit (escKeyOff t) (escKeyLen.getD t 0).toNat, t + 1)).find?
        (·.1 == str)).map (·.2)).getD 0 := by
  rw [escw_keyTable, List.find?_map]
  unfold Key.ofString
  simp only [Function.comp_def]
  cases keyTable.find? (·.1 == str) with
  | none => rfl
  | some p => rfl

section key
variable (h64 : System.Platform.numBits = 64) (b : Array UInt8) (hsize : b.size < 2 ^ 63) (i ke : Word)
    (hik : (i + 1).toNat ≤ ke.toNat) (he : ke.toNat ≤ b.size)
include h64 hsize hik he

/-- The loop's model from spelling `t`, once the key's body decodes to `str`. -/
theorem keySlowW_ok (str : String)
    (hd : decN b (i + 1).toNat ke.toNat = .ok str) :
    ∀ d t, t + d = 71 → keySlowW b i ke (UInt64.ofNat t) (UInt64.ofNat (escKeyOff t)) =
      UInt64.ofNat (((((List.range' t d).map
        fun t => (escLit (escKeyOff t) (escKeyLen.getD t 0).toNat, t + 1)).find? (·.1 == str)).map (·.2)).getD 0) := by
  intro d
  induction d with
  | zero =>
    intro t ht
    rw [keySlowW, ite_eq_right (by rw [UInt64.lt_iff_toNat_lt]; simp; omega)]
    rfl
  | succ d ih =>
    intro t ht
    have ht' : (UInt64.ofNat t).toNat = t := UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
    have hb := escKey_bound t (by omega)
    have ho : (UInt64.ofNat (escKeyOff t)).toNat = escKeyOff t :=
      UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
    have hl : (escKeyLen.getD t 0).toUInt64.toNat = (escKeyLen.getD t 0).toNat := by simp
    rw [keySlowW, ite_eq_left (by rw [UInt64.lt_iff_toNat_lt, ht']; simp; omega), ht',
      escEqW_eq h64 b hsize (i + 1) ke _ _ hik he (by rw [ho, hl]; exact hb), ho, hl,
      List.range'_succ, List.map_cons, List.find?_cons]
    simp only [escEqN, hd]
    by_cases hs : str = escLit (escKeyOff t) (escKeyLen.getD t 0).toNat
    · simp only [hs, ite_true, beq_self_eq_true, Option.map_some, Option.getD_some]
      rw [ite_eq_left (by decide)]
      simp [UInt64.ofNat_add]
    · have hs' : (escLit (escKeyOff t) (escKeyLen.getD t 0).toNat == str) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => hs h.symm
      simp only [hs, ite_false, hs', show (UInt64.ofNat 0 : Word) = 0 from rfl, ne_eq,
        not_true_eq_false, ite_false]
      rw [show UInt64.ofNat t + 1 = UInt64.ofNat (t + 1) by simp [UInt64.ofNat_add],
        show UInt64.ofNat (escKeyOff t) + (escKeyLen.getD t 0).toUInt64 = UInt64.ofNat (escKeyOff (t + 1)) by
          rw [escKeyOff_succ t (by omega)]; apply UInt64.toNat_inj.mp; simp]
      exact ih (t + 1) (by omega)

/-- The loop's model from spelling `t`, when the key's body does not decode. -/
theorem keySlowW_err (err : ErrTag) (hd : decN b (i + 1).toNat ke.toNat = .error err) :
    ∀ d t, t + d = 71 → keySlowW b i ke (UInt64.ofNat t) (UInt64.ofNat (escKeyOff t)) = 0 := by
  intro d
  induction d with
  | zero =>
    intro t ht
    obtain rfl : t = 71 := by omega
    rw [keySlowW, ite_eq_right (by decide)]
  | succ d ih =>
    intro t ht
    have ht' : (UInt64.ofNat t).toNat = t := UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
    have hb := escKey_bound t (by omega)
    have ho : (UInt64.ofNat (escKeyOff t)).toNat = escKeyOff t :=
      UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
    have hl : (escKeyLen.getD t 0).toUInt64.toNat = (escKeyLen.getD t 0).toNat := by simp
    rw [keySlowW, ite_eq_left (by rw [UInt64.lt_iff_toNat_lt, ht']; simp; omega), ht',
      escEqW_eq h64 b hsize (i + 1) ke _ _ hik he (by rw [ho, hl]; exact hb)]
    simp only [escEqN, hd, show (UInt64.ofNat 0 : Word) = 0 from rfl, ne_eq, not_true_eq_false,
      ite_false]
    rw [show UInt64.ofNat t + 1 = UInt64.ofNat (t + 1) by simp [UInt64.ofNat_add],
      show UInt64.ofNat (escKeyOff t) + (escKeyLen.getD t 0).toUInt64 = UInt64.ofNat (escKeyOff (t + 1)) by
        rw [escKeyOff_succ t (by omega)]; apply UInt64.toNat_inj.mp; simp]
    exact ih (t + 1) (by omega)

/-- **`key_slow`'s model is `keySlowN`.** -/
theorem keySlowW_eq (hi : i.toNat + 1 < 2 ^ 64) :
    keySlowW b i ke 0 0 = UInt64.ofNat (keySlowN b i.toNat ke.toNat) := by
  have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  unfold keySlowN
  cases hd : decN b (i.toNat + 1) ke.toNat with
  | error err =>
    rw [← hi1] at hd
    exact keySlowW_err h64 b hsize i ke hik he err hd 71 0 rfl
  | ok str =>
    rw [← hi1] at hd
    have h := keySlowW_ok h64 b hsize i ke hik he str hd 71 0 rfl
    simp only
    rw [key_ofString_ctorIdx, List.range_eq_range']
    exact h

end key

end L.Scan.Esc
