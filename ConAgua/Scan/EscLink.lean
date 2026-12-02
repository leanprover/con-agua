module

public import ConAgua.Scan.EscSpec
public import ConAgua.Scan.Str
public import ConAgua.Scan.StrLink
import ConAgua.Scan.Link
import ConAgua.Scan.Utf8Link

@[expose] public section

/-!
# The slow paths' walk against con-leche's `unescapeGo`

`esc_eq`, `esc_digits` (`ConAgua.Scan.Esc`) walk a string body one decoded character at a time
(`esc_next`, model `escNextN`) and stop at the first character that is not ASCII. con-leche decodes
the whole body (`unescapeGo`: a raw run at once by `String.fromUTF8?`, an escape on its own) and
then compares. They agree because the text they compare with is ASCII:

* `unescapeGo_prefix`: what `unescapeGo` returns extends its accumulator.
* `fromUTF8?_ascii_cons`, `unescapeGo_ascii`: a raw ASCII byte other than a backslash is one
  character of its run, so con-leche's decoding can take it alone.
* `fromUTF8?_high`, `unescapeGo_high`: a raw byte `≥ 0x80` starts a non-ASCII character, or the
  body does not decode.
* `escNext_ok`, `escNext_bad`: one step of the walk against con-leche, at a body position.
* `escEqW_eq`, `escDigW_eq`, `keySlowW_eq`: the walks' models are `escEqN`, `escDigitsN`,
  `keySlowN` (`ConAgua.Scan.EscSpec`).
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

end L.Scan.Esc
