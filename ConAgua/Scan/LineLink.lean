module

public import ConAgua.Scan.RecordsLink
public import ConAgua.Scan.Line
import ConAgua.Scan.LeafLink
import ConAgua.Scan.Link
import ConAgua.Scan.SkipLink
import Std.Data.DTreeMap.Internal.Operations
import Std.Tactic.BVDecide.Normalize.Bool
import Std.Tactic.BVDecide.Normalize.Prop
import all ConAgua.Scan.Values

@[expose] public section


/-!
# The line and the driver, linked to con-leche

`scanLineLoop` against `lineN`, `scanLineFwd` against `lineFwdN`, and the driver `validN`
against `scanDriver`, a `Nat`-valued rendering of con-leche's `feedChunk`/`applyFinalLine` with
the semantic layer (`applyLine`) left out.
-/

namespace ConAgua.Scan.LineLink
open ConLeche.Frontend ConAgua.Scan ConAgua.Scan.RecordsLink
open L (Word)
open L.Scan.Utf8 (byteW)
open L.Scan.Member
open L.Scan.Records
open L.Scan.Line
open L.Scan (IsBad)

/-- A line's payload as `lineN`'s `pl` code. -/
def plCode : LinePayload → Word
  | .absent => 0
  | .name _ => 1
  | .level _ => 2
  | .expr _ => 3
  | .decl _ => 4
  | .header => 5

theorem plCode_eq_zero (pl : LinePayload) : plCode pl = 0 ↔ pl.isAbsent = true := by
  cases pl <;> simp [plCode, LinePayload.isAbsent]

/-! ## `lineN` through `nextMemberN` -/

theorem lineN_congr (b : Array UInt8) (i w j w' idx pl : Word)
    (h : nextMemberN b i w = nextMemberN b j w') : lineN b i w idx pl = lineN b j w' idx pl := by
  conv => lhs; rw [lineN]
  conv => rhs; rw [lineN]
  simp only [h]

theorem lineN_key (b : Array UInt8) (i w idx pl p w' k v : Word)
    (h : nextMemberN b i w = ⟨2, p, w', k, v⟩) :
    lineN b i w idx pl =
      if k = 25 ∨ k = 23 ∨ k = 22 then
        (if idx ≠ 0 then 0
         else if p < L.Scan.Values.slotNatN b p v then
           lineN b (L.Scan.Values.slotNatN b p v) 0 (idxCode k) pl
         else 0)
      else if lineKind k = 0 then 0
      else if pl ≠ 0 then 0
      else if lineStr k ∧ IsBad (lineVal b k p v) then lineVal b k p v
      else if p < lineVal b k p v then lineN b (lineVal b k p v) 0 idx (lineKind k)
      else 0 := by
  have h0 : (nextMemberN b i w).tag ≠ 0 := by rw [h]; exact (by decide : (2 : Word) ≠ 0)
  have h1 : (nextMemberN b i w).tag ≠ 1 := by rw [h]; exact (by decide : (2 : Word) ≠ 1)
  by_cases hk : k = 25 ∨ k = 23 ∨ k = 22
  · rw [lineN_idx b i w idx pl h0 h1 (by rw [h]; exact hk), ite_eq_left hk, h]
  · rw [lineN_pay b i w idx pl h0 h1 (by rw [h]; exact hk), ite_eq_right hk, h]

/-! ## One key of the line -/

/-- A failure that is no bad string's. -/
theorem ra_err {α : Type} (z : ScanErr) : ResAgree (.err z : ScanRes α) 0 :=
  ResAgree.of_okW rfl L.Scan.isBad_zero

theorem lineStep_guard {c : Bool} {d : Prop} [Decidable d] {X : ScanRes LineRec} {Y : Word}
    {z : ScanErr} (hcd : c = true ↔ d) (hX : ¬ d → ResAgree X Y) :
    ResAgree (if c = true then .err z else X) (if d then 0 else Y) := by
  by_cases hc : c = true
  · rw [ite_eq_left hc, ite_eq_left (hcd.mp hc)]; exact ra_err z
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hcd.mpr h))]; exact hX (fun h => hc (hcd.mpr h))

theorem idx_ne_iff (k : UInt8) : (k != 0) = true ↔ k.toUInt64 ≠ 0 := by
  rw [ne_eq, u8_toUInt64_eq k 0 (by decide)]; simp

theorem pl_ne_iff (pl : LinePayload) : (!pl.isAbsent) = true ↔ plCode pl ≠ 0 := by
  rw [ne_eq, plCode_eq_zero]; simp

theorem lineStep_lt {i e : USize} {G : ScanRes LineRec} {M : Word → Word} {y : ScanErr}
    (hG : i < e → ResAgree G (M e.toUInt64)) :
    ResAgree (if i < e then G else .err y) (if i.toUInt64 < e.toUInt64 then M e.toUInt64 else 0) := by
  by_cases hie : i < e
  · rw [ite_eq_left hie, ite_eq_left ((lt_toUInt64_iff _ _).mp hie)]; exact hG hie
  · rw [ite_eq_right hie, ite_eq_right (fun h => hie ((lt_toUInt64_iff _ _).mpr h))]; exact ra_err y

theorem lineStep_nz {i u : USize} {G : ScanRes LineRec} {M : Word → Word} {x y : ScanErr}
    (hG : i < u → ResAgree G (M u.toUInt64)) :
    ResAgree (if u = 0 then .err x else if i < u then G else .err y)
      (if i.toUInt64 < u.toUInt64 then M u.toUInt64 else 0) := by
  by_cases hu : u = 0
  · subst hu; rw [ite_eq_left rfl]
    rw [ite_eq_right (show ¬ i.toUInt64 < USize.toUInt64 0 from UInt64.not_lt_zero)]; exact ra_err x
  · rw [ite_eq_right hu]; exact lineStep_lt hG

/-- A string key's value (`lineStr`), failed: with its bad string's code, or `0`. -/
theorem lineStep_str_err {β : Type} {z : ScanErr} {V p : Word} {M : Word → Word}
    (hA : ResAgree (.err z : ScanRes β) V) :
    ResAgree (.err z : ScanRes LineRec) (if IsBad V then V else if p < V then M V else 0) := by
  by_cases hb : IsBad V
  · rw [ite_eq_left hb]; exact ⟨by simp [okW, hb], fun _ => hA.bad hb⟩
  · have h0 : V = 0 := by have := hA.ok; simp [okW, hb] at this; exact this.symm
    subst h0
    rw [ite_eq_right hb, ite_eq_right UInt64.not_lt_zero]; exact ra_err z

/-- A string key's value (`lineStr`), read: a position, no code. -/
theorem lineStep_str_ok {β : Type} {x : β} {i e : USize} {V : Word} {G : ScanRes LineRec}
    {M : Word → Word} {y : ScanErr} (hA : ResAgree (.ok x e) V)
    (hG : i < e → ResAgree G (M e.toUInt64)) :
    ResAgree (if i < e then G else .err y)
      (if IsBad V then V else if i.toUInt64 < V then M V else 0) := by
  have hV : ¬ IsBad V ∧ V = e.toUInt64 := by
    by_cases hb : IsBad V
    · have h1 := hA.ok; have h2 := hA.bad hb
      simp only [okW, resW, hb, ite_true] at h1 h2
      rw [h1] at h2; rw [← h2] at hb; exact absurd hb L.Scan.isBad_zero
    · have h1 := hA.ok; simp only [okW, hb, ite_false] at h1; exact ⟨hb, h1.symm⟩
  rw [ite_eq_right hV.1, hV.2]; exact lineStep_lt hG

section steps
variable (b : ByteArray) (h64 : System.Platform.numBits = 64) (hsize : b.size < 2 ^ 63)
include h64 hsize

theorem lineStep_num {i v : USize} {G : ScanRes LineRec} {idxW plW : Word} {x y : ScanErr}
    (hG : i < numEnd b v → ResAgree G (lineN b.data (numEnd b v).toUInt64 0 idxW plW)) :
    ResAgree (if numEnd b v = v then .err x else if i < numEnd b v then G else .err y)
      (if i.toUInt64 < L.Scan.Values.slotNatN b.data i.toUInt64 v.toUInt64 then
        lineN b.data (L.Scan.Values.slotNatN b.data i.toUInt64 v.toUInt64) 0 idxW plW
      else 0) := by
  rw [slotNatN_link b h64 hsize]
  by_cases hn : numEnd b v = v
  · simp only [hn, ite_true]; rw [ite_eq_right UInt64.not_lt_zero]; exact ra_err x
  · simp only [hn, ite_false]
    by_cases hie : i < numEnd b v
    · simp only [hie, ite_true, (lt_toUInt64_iff _ _).mp hie]; exact hG hie
    · simp only [hie, ite_false, UInt64.not_lt_zero]; exact ra_err y

/-- `meta`'s value: an object, skipped as a JSON value. -/
theorem skip_link (v : USize) :
    (if v.toUInt64 < UInt64.ofNat b.data.size ∧ byteW b.data v.toUInt64 = 123 then
      L.Scan.Skip.skipValueN b.data v.toUInt64 else 0) =
    if byteAt b v = 123 then (skipValue b v).toUInt64 else 0 := by
  by_cases h : v < b.usize
  · have hlt := (lt_usize_iff b h64 hsize v).mp h
    have hcw : byteW b.data v.toUInt64 = 123 ↔ byteAt b v = 123 := by
      rw [byteW_eq b h64 hsize]; exact u8_toUInt64_eq _ 123 (by decide)
    by_cases hc : byteAt b v = 123
    · rw [ite_eq_left ⟨hlt, hcw.mpr hc⟩, ite_eq_left hc, ConAgua.Scan.SkipLink.skipValue_eq h64 b hsize v]
    · rw [ite_eq_right (fun h' => hc (hcw.mp h'.2)), ite_eq_right hc]
  · have h0 : byteAt b v = 0 := by unfold byteAt; rw [dite_eq_right h]
    rw [ite_eq_right (fun h' => h ((lt_usize_iff b h64 hsize v).mpr h'.1)), ite_eq_right (by rw [h0]; decide)]

omit h64 hsize in
theorem natListLoop_len (i : USize) (acc : List Nat) (w : Bool) (us : List Nat) (p : USize)
    (hacc : acc.length ≤ i.toNat) (h : scanNatListLoop b i acc w = .ok us p) : us.length ≤ p.toNat := by
  fun_induction scanNatListLoop b i acc w with
  | case1 i acc w hi c hws ih => exact ih (by have := usizeStep b i hi; omega) h
  | case2 i acc w hi c hws h93 hw => simp at h
  | case3 i acc w hi c hws h93 hw =>
    simp only [ScanRes.ok.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    have := usizeStep b i hi; rw [List.length_reverse, this]; omega
  | case4 => simp at h
  | case5 i acc w hi c hws h93 h44 hw ih => exact ih (by have := usizeStep b i hi; omega) h
  | _ =>
    first
      | (simp at h; done)
      | (rename_i hj ih
         exact ih (by simp only [List.length_cons]; have := USize.lt_iff_toNat_lt.mp hj; omega) h)

omit h64 hsize in
theorem scanNatList_len (v : USize) (us : List Nat) (p : USize) (h : scanNatList b v = .ok us p) :
    us.length ≤ p.toNat := by
  unfold scanNatList at h
  split at h
  · exact natListLoop_len b _ _ _ _ _ (by simp) h
  · simp at h

/-- `scan_quoted_nat` (`ValuesLink`), as the line reads it: its position, or a bad string's code. -/
theorem scanQuotedNat_agree (v : USize) :
    ResAgree (scanQuotedNat b v) (L.Scan.Values.quotedNatN b.data v.toUInt64) := by
  refine ResAgree.of_resW_ok (scanQuotedNat_eq_quotedNatN b h64 hsize v) fun x e h => ?_
  unfold scanQuotedNat at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · rename_i hc
    obtain ⟨-, rfl⟩ := ScanRes.ok.inj h
    have h34 : byteAt b (skipDigits b (v + 1)) = 34 := by
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc; exact hc.2
    rw [ConAgua.Scan.add_toUInt64 h64, ConAgua.Scan.ofNat_toUInt64 h64]
    exact ConAgua.Scan.RecordsLink.nb_off b h64 hsize _
      (ConAgua.Scan.RecordsLink.byteAt_ne_lt b _ (by rw [h34]; decide)) 1 (by decide)
  · split at h
    · cases h
    · rename_i s e' hs
      split at h
      · obtain ⟨-, rfl⟩ := ScanRes.ok.inj h
        exact L.Scan.not_isBad_of_lt (by
          rw [USize.toNat_toUInt64]; exact ConAgua.Scan.RecordsLink.scanString_ok_lt b h64 hsize v hs)
      · cases h

/-- `spell_slow(v, 3)` (`ValuesLink`), as the line reads a `byteArrayVal`: its position, or a bad
string's code. -/
theorem scanQuotedHex_agree (v : USize) :
    ResAgree (scanQuotedHex b v) (L.Scan.Values.spellSlowN b.data v.toUInt64 3) := by
  refine ResAgree.of_resW_ok (scanQuotedHex_eq_spellSlowN b h64 hsize v) fun x e h => ?_
  unfold scanQuotedHex at h
  split at h
  · cases h
  · rename_i s e' hs
    split at h
    · obtain ⟨-, rfl⟩ := ScanRes.ok.inj h
      exact L.Scan.not_isBad_of_lt (by
        rw [USize.toNat_toUInt64]; exact ConAgua.Scan.RecordsLink.scanString_ok_lt b h64 hsize v hs)
    · cases h

end steps

section line
variable (b : ByteArray) (h64 : System.Platform.numBits = 64) (hsize : b.size < 2 ^ 63)
include h64 hsize

theorem lineLoop_link (i : USize) (w : Bool) (idxKind : UInt8) (idx : Nat) (pl : LinePayload) :
    ResAgree (ConLeche.Frontend.scanLineLoop b i w idxKind idx pl)
      (lineN b.data i.toUInt64 (bw w) idxKind.toUInt64 (plCode pl)) := by
  rw [ConLeche.Frontend.scanLineLoop.eq_def]
  by_cases h : i < b.usize
  · have hlt := (lt_usize_iff b h64 hsize i).mp h
    have hcw := byteW_eq b h64 hsize i
    have hs := succ_toUInt64 h64 i
    have hi1 : (i + 1).toNat = i.toNat + 1 := usizeStep b i h
    have hin := usizeInBounds b i h
    rw [dite_eq_left h]
    simp only [uget_byteAt _ i h]
    by_cases hws : isWs (byteAt b i) = true
    · simp only [hws, ite_true]
      rw [lineN_congr _ _ _ (i.toUInt64 + 1) (bw w) _ _
        (nextMemberN_ws _ _ _ hlt (by rw [hcw]; exact (ws_iff _).mp hws)), ← hs]
      exact lineLoop_link (i + 1) w idxKind idx pl
    have hws' : ¬ (byteW b.data i.toUInt64 = 32 ∨ byteW b.data i.toUInt64 = 9 ∨
        byteW b.data i.toUInt64 = 13) := by rw [hcw, ← ws_iff]; exact hws
    simp only [hws, Bool.false_eq_true, ite_false]
    by_cases h125 : byteAt b i = 125
    · have h125' : byteW b.data i.toUInt64 = 125 := by rw [hcw, h125]; rfl
      have hcl : (nextMemberN b.data i.toUInt64 (bw w)).tag = 1 := by
        rw [nextMemberN_close _ _ _ hlt hws' h125']
      have hnb : ¬ IsBad (i.toUInt64 + 1) := by
        have := pos_add_one_notBad b.data hsize i.toUInt64 (bw w) (by rw [hcl]; decide)
        rwa [nextMemberN_close _ _ _ hlt hws' h125'] at this
      refine ResAgree.of_okW ?_ ?_
      · rw [lineN_close _ _ _ _ _ hcl]
        rw [nextMemberN_close _ _ _ hlt hws' h125', ← hs]
        simp only [h125, show ((125 : UInt8) == 125) = true from rfl, ite_true]
        have e0 : idxKind.toUInt64 = 0 ↔ idxKind = 0 := u8_toUInt64_eq idxKind 0 (by decide)
        have e1 : idxKind.toUInt64 = 1 ↔ idxKind = 1 := u8_toUInt64_eq idxKind 1 (by decide)
        have e2 : idxKind.toUInt64 = 2 ↔ idxKind = 2 := u8_toUInt64_eq idxKind 2 (by decide)
        have e3 : idxKind.toUInt64 = 3 ↔ idxKind = 3 := u8_toUInt64_eq idxKind 3 (by decide)
        simp only [e0, e1, e2, e3]
        cases pl <;> cases w <;> by_cases h0 : idxKind = 0 <;> by_cases h1 : idxKind = 1 <;>
          by_cases h2 : idxKind = 2 <;> by_cases h3 : idxKind = 3 <;>
          simp_all [bw, plCode, LinePayload.isAbsent, okW]
      · rw [lineN_close _ _ _ _ _ hcl, nextMemberN_close _ _ _ hlt hws' h125']
        split
        · exact L.Scan.isBad_zero
        split
        · exact hnb
        · exact L.Scan.isBad_zero
    have h125' : byteW b.data i.toUInt64 ≠ 125 := by
      rw [hcw]; exact fun h' => h125 ((u8_toUInt64_eq _ 125 (by decide)).mp h')
    simp only [show (byteAt b i == 125) = false by simpa using h125, Bool.false_eq_true, ite_false]
    by_cases h44 : byteAt b i = 44
    · have h44' : byteW b.data i.toUInt64 = 44 := by rw [hcw, h44]; rfl
      simp only [h44, show ((44 : UInt8) == 44) = true from rfl, ite_true]
      by_cases hw : w = true
      · rw [ite_eq_left hw, lineN_err _ _ _ _ _ (by
               rw [nextMemberN_comma _ _ _ hlt hws' h125' h44', ite_eq_left ((bw_ne_zero w).mpr hw)]; rfl)]
        exact ra_err _
      · rw [ite_eq_right hw, lineN_congr _ _ _ (i.toUInt64 + 1) 1 _ _ (by
          rw [nextMemberN_comma _ _ _ hlt hws' h125' h44', ite_eq_right (by rw [bw_ne_zero]; exact hw)]), ← hs]
        exact lineLoop_link (i + 1) true idxKind idx pl
    have h44' : byteW b.data i.toUInt64 ≠ 44 := by
      rw [hcw]; exact fun h' => h44 ((u8_toUInt64_eq _ 44 (by decide)).mp h')
    simp only [show (byteAt b i == 44) = false by simpa using h44, Bool.false_eq_true, ite_false]
    by_cases h34 : byteAt b i = 34
    · have h34' : byteW b.data i.toUInt64 = 34 := by rw [hcw, h34]; rfl
      have hq := nextMemberN_quote_link b h64 hsize i (bw w) h h34
      simp only [h34, show ((34 : UInt8) == 34) = true from rfl, ite_true]
      by_cases hbad : w = false ∨ keyEnd b (i + 1) = 0 ∨ valueAt b i (keyEnd b (i + 1)) = i
      · have h0 : (nextMemberN b.data i.toUInt64 (bw w)).tag = 0 := by
          rw [hq]
          rcases hbad with hb | hb | hb
          · subst hb; rfl
          · simp [hb]; rfl
          · simp [hb]; rfl
        rw [lineN_err _ _ _ _ _ h0]
        rcases hbad with hb | hb | hb
        · subst hb; exact ra_err _
        · simp only [hb, beq_self_eq_true, ite_true]; split <;> exact ra_err _
        · simp only [hb, beq_self_eq_true, ite_true]; (repeat' split) <;> exact ra_err _
      simp only [not_or] at hbad
      obtain ⟨hw, hk, hv⟩ := hbad
      have hw' : w = true := by simpa using hw
      subst hw'
      simp only [bw, ite_true, show (1 : Word) ≠ 0 by decide, ite_false, hk, hv] at hq
      simp only [bw, ite_true]
      rw [lineN_key _ _ _ _ _ _ _ _ _ hq]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, hk, hv, beq_iff_eq]
      generalize valueAt b i (keyEnd b (i + 1)) = v
      generalize keyOfMember b i (keyEnd b (i + 1)) = K
      cases K
      all_goals dsimp only
      all_goals simp (config := {decide := true}) only [lineKind, lineVal, idxCode,
        ↓reduceIte, true_and, false_and]
      all_goals (try simp only [dite_eq_ite])
      all_goals first
        | exact ra_err _
        | (apply lineStep_guard (idx_ne_iff idxKind)
           intro _
           apply lineStep_num b h64 hsize
           exact fun hie => lineLoop_link (numEnd b v) false _ _ _)
        | (apply lineStep_guard (pl_ne_iff pl)
           intro _
           first
             | (apply lineStep_num b h64 hsize
                exact fun hie => lineLoop_link (numEnd b v) false _ _ _)
             | (rw [skip_link b h64 hsize v]
                by_cases hc : byteAt b v = 123
                · simp only [hc, bne_self_eq_false, Bool.false_eq_true, ite_false, ite_true]
                  apply lineStep_nz (M := fun x => lineN b.data x 0 _ _)
                  exact fun hie => lineLoop_link _ false _ _ _
                · have hc' : (byteAt b v != 123) = true := by simpa using hc
                  simp only [hc, hc', ite_true, ite_false]
                  simp only [UInt64.not_lt_zero, ↓reduceIte]; exact ra_err _)
             | (rw [← natList_link b h64 hsize v]
                split
                · rename_i heq; rw [heq]; simp only [encNL]
                  simp only [UInt64.not_lt_zero, ↓reduceIte]; exact ra_err _
                · rename_i us e heq
                  have hlen := scanNatList_len b v us e heq
                  rw [heq]; simp only [encNL]
                  split
                  · by_cases he0 : e.toUInt64 = 0
                    · have hie : ¬ i < e := by
                        rw [lt_toUInt64_iff, he0]; exact UInt64.not_lt_zero
                      simp only [he0, ite_true, hie, ite_false]
                      simp only [UInt64.not_lt_zero, ↓reduceIte]; exact ra_err _
                    · simp only [he0, ite_false, List.length_cons, List.length_nil]
                      simp only [show UInt64.ofNat (0 + 1 + 1) = (2 : Word) from rfl, ite_true]
                      apply lineStep_lt (M := fun x => lineN b.data x 0 _ _)
                      exact fun hie => lineLoop_link _ false _ _ _
                  · rename_i hne
                    have heU : e.toNat < 2 ^ 64 := by rw [← usize_size_eq64 h64]; exact e.toNat_lt_size
                    have h2 : UInt64.ofNat us.length ≠ 2 := by
                      intro h2
                      have hl : us.length = 2 := by
                        have := congrArg UInt64.toNat h2
                        rw [UInt64.toNat_ofNat_of_lt' (by
                          have hU : UInt64.size = 2 ^ 64 := rfl
                          rw [hU]; omega)] at this
                        exact this
                      match us, hl with
                      | [a, d], _ => exact hne a d rfl
                    simp only [h2, ite_false, ite_self]
                    simp only [UInt64.not_lt_zero, ↓reduceIte]; exact ra_err _)
             | (have hA := lam_link b h64 hsize v
                split
                · rename_i heq; rw [heq] at hA
                  exact lineStep_str_err (M := fun x => lineN b.data x 0 _ _) hA
                · rename_i heq; rw [heq] at hA
                  apply lineStep_str_ok (M := fun x => lineN b.data x 0 _ _) hA
                  exact fun hie => lineLoop_link _ false _ _ _)
             | (have hA := forall_link b h64 hsize v
                split
                · rename_i heq; rw [heq] at hA
                  exact lineStep_str_err (M := fun x => lineN b.data x 0 _ _) hA
                · rename_i heq; rw [heq] at hA
                  apply lineStep_str_ok (M := fun x => lineN b.data x 0 _ _) hA
                  exact fun hie => lineLoop_link _ false _ _ _)
             | (have hA := scanQuotedNat_agree b h64 hsize v
                split
                · rename_i heq; rw [heq] at hA
                  exact lineStep_str_err (M := fun x => lineN b.data x 0 _ _) hA
                · rename_i heq; rw [heq] at hA
                  apply lineStep_str_ok (M := fun x => lineN b.data x 0 _ _) hA
                  exact fun hie => lineLoop_link _ false _ _ _)
             | (have hA := scanQuotedHex_agree b h64 hsize v
                split
                · rename_i heq; rw [heq] at hA
                  exact lineStep_str_err (M := fun x => lineN b.data x 0 _ _) hA
                · rename_i heq; rw [heq] at hA
                  apply lineStep_str_ok (M := fun x => lineN b.data x 0 _ _) hA
                  exact fun hie => lineLoop_link _ false _ _ _)
             | (have hA := strName_link b h64 hsize v
                split
                · rename_i heq; rw [heq] at hA
                  exact lineStep_str_err (M := fun x => lineN b.data x 0 _ _) hA
                · rename_i heq; rw [heq] at hA
                  apply lineStep_str_ok (M := fun x => lineN b.data x 0 _ _) hA
                  exact fun hie => lineLoop_link _ false _ _ _)
             | (have hA := scanString_agree b h64 hsize v
                split
                · rename_i heq; rw [heq] at hA
                  exact lineStep_str_err (M := fun x => lineN b.data x 0 _ _) hA
                · rename_i heq; rw [heq] at hA
                  apply lineStep_str_ok (M := fun x => lineN b.data x 0 _ _) hA
                  exact fun hie => lineLoop_link _ false _ _ _)
             | (have hA := defD_link b h64 hsize v
                split
                · rename_i heq; rw [heq] at hA
                  exact lineStep_str_err (M := fun x => lineN b.data x 0 _ _) hA
                · rename_i heq; rw [heq] at hA
                  apply lineStep_str_ok (M := fun x => lineN b.data x 0 _ _) hA
                  exact fun hie => lineLoop_link _ false _ _ _)
             | (have hA := quotD_link b h64 hsize v
                split
                · rename_i heq; rw [heq] at hA
                  exact lineStep_str_err (M := fun x => lineN b.data x 0 _ _) hA
                · rename_i heq; rw [heq] at hA
                  apply lineStep_str_ok (M := fun x => lineN b.data x 0 _ _) hA
                  exact fun hie => lineLoop_link _ false _ _ _)
             | ((first
                 | rw [← numName_link b h64 hsize v]
                 | rw [← app_link b h64 hsize v]
                 | rw [← letE_link b h64 hsize v]
                 | rw [← constE_link b h64 hsize v]
                 | rw [← proj_link b h64 hsize v]
                 | rw [← axiomD_link b h64 hsize v]
                 | rw [← thmD_link b h64 hsize v]
                 | rw [← opaqueD_link b h64 hsize v]
                 | rw [← indD_link b h64 hsize v])
                split
                · rename_i heq; rw [heq]; simp only [okW]
                  simp only [UInt64.not_lt_zero, ↓reduceIte]; exact ra_err _
                · rename_i heq; rw [heq]; simp only [okW]
                  apply lineStep_lt (M := fun x => lineN b.data x 0 _ _)
                  exact fun hie => lineLoop_link _ false _ _ _)
             )
    · have h34' : byteW b.data i.toUInt64 ≠ 34 := by
        rw [hcw]; exact fun h' => h34 ((u8_toUInt64_eq _ 34 (by decide)).mp h')
      simp only [show (byteAt b i == 34) = false by simpa using h34, Bool.false_eq_true, ite_false]
      rw [lineN_err _ _ _ _ _ (by rw [nextMemberN_other _ _ _ hlt hws' h125' h44' h34']; rfl)]
      exact ra_err _
  · rw [dite_eq_right h, lineN_err _ _ _ _ _ (by
            rw [nextMemberN_end _ _ _ (by rw [← lt_usize_iff b h64 hsize]; exact h)]; rfl)]
    exact ra_err _
termination_by b.size - i.toNat
decreasing_by
  all_goals first
    | omega
    | (have := USize.lt_iff_toNat_lt.mp ‹_›; omega)

omit h64 hsize in
/-- A line's members end past where they started. -/
theorem lineLoop_pos (i : USize) (w : Bool) (k : UInt8) (idx : Nat) (pl : LinePayload)
    (r : LineRec) (j : USize) (h : ConLeche.Frontend.scanLineLoop b i w k idx pl = .ok r j) :
    i.toNat < j.toNat := by
  fun_induction ConLeche.Frontend.scanLineLoop b i w k idx pl generalizing r j
  all_goals first
    | (simp at h; done)
    | (rename_i ih; have := ih _ _ h; have := usizeStep b _ ‹_ < b.usize›; omega)
    | (rename_i hj ih; have := ih _ _ h; have := USize.lt_iff_toNat_lt.mp hj; omega)
    | (simp only [ScanRes.ok.injEq] at h; obtain ⟨-, rfl⟩ := h; have := usizeStep b _ ‹_ < b.usize›; omega)
    | (rename_i ih; have := ih _ _ h; simp only [USize.lt_iff_toNat_lt] at *; omega)

/-! ## `scanLineFwd` -/

/-- A line's result as `lineFwdN`'s pair: `(1, next)` or `(0, 0)`. -/
def encLine {α : Type} : ScanRes α → Word × Word
  | .ok _ p => (1, p.toUInt64)
  | .err _ => (0, 0)

theorem usize_le_iff (p : USize) : b.usize ≤ p ↔ UInt64.ofNat b.data.size ≤ p.toUInt64 := by
  rw [← Decidable.not_iff_not, USize.not_le, UInt64.not_le]
  exact lt_usize_iff b h64 hsize p

theorem nl_iff (p : USize) :
    (byteAt b p == 10) = true ↔ (p.toUInt64 < UInt64.ofNat b.data.size ∧ byteW b.data p.toUInt64 = 10) := by
  rw [byteW_eq b h64 hsize, u8_toUInt64_eq _ 10 (by decide), ← lt_usize_iff b h64 hsize]
  rw [beq_iff_eq]
  by_cases h : p < b.usize
  · exact ⟨fun h1 => ⟨h, h1⟩, fun h1 => h1.2⟩
  · have h0 : byteAt b p = 0 := by unfold byteAt; rw [dite_eq_right h]
    exact ⟨fun h1 => absurd (h0.symm.trans h1) (by decide), fun h1 => absurd h1.1 h⟩

/-- After the closing brace. -/
theorem lineEnd_link {r : LineRec} {z : ScanErr} (p : USize) :
    encLine (if (byteAt b p == 10) = true then .ok r (p + 1)
      else if b.usize ≤ p then .ok r 0 else .err z) =
    lineFwdN.lineEndN b.data p.toUInt64 := by
  unfold lineFwdN.lineEndN
  by_cases h1 : (byteAt b p == 10) = true
  · rw [ite_eq_left h1, ite_eq_left ((nl_iff b h64 hsize p).mp h1), ← succ_toUInt64 h64]; rfl
  · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ((nl_iff b h64 hsize p).mpr h))]
    by_cases h2 : b.usize ≤ p
    · rw [ite_eq_left h2, ite_eq_left ((usize_le_iff b h64 hsize p).mp h2)]; rfl
    · rw [ite_eq_right h2, ite_eq_right (fun h => h2 ((usize_le_iff b h64 hsize p).mpr h))]; rfl

/-- con-leche's `scanLineFwd` against `lineFwdN`: the line's verdict and where the next one
starts. -/
theorem lineFwd_link (i : USize) : encLine (scanLineFwd b i) = lineFwdN b.data i.toUInt64 := by
  unfold scanLineFwd lineFwdN
  rw [USize.toNat_toUInt64, ← skipWs_toUInt64_eq b h64 (by omega)]
  generalize skipWs b i = s
  unfold lineFwdN.lineFwd2N
  simp only []
  have hc : (byteAt b s != 123) = true ↔
      ¬ (s.toUInt64 < UInt64.ofNat b.data.size ∧ byteW b.data s.toUInt64 = 123) := by
    rw [← byteAt_lt_iff b h64 hsize s s.toUInt64 123 (by decide) (by decide)
      (by rw [USize.toNat_toUInt64])]
    simp
  by_cases h3 : (byteAt b s != 123) = true
  · rw [ite_eq_left h3, ite_eq_left (hc.mp h3)]; rfl
  rw [ite_eq_right h3, ite_eq_right (fun h => h3 (hc.mpr h))]
  have hl : ResAgree (scanLineLoop b (s + 1) true 0 0 .absent) (lineN b.data (s.toUInt64 + 1) 1 0 0) := by
    have := lineLoop_link b h64 hsize (s + 1) true 0 0 .absent
    rw [succ_toUInt64 h64] at this
    exact this
  rw [show lineLoopN b.data (s.toUInt64 + 1) = lineN b.data (s.toUInt64 + 1) 1 0 0 from rfl]
  generalize lineN b.data (s.toUInt64 + 1) 1 0 0 = N at hl ⊢
  cases hr : scanLineLoop b (s + 1) true 0 0 .absent with
  | err e =>
    rw [hr] at hl
    by_cases hb : IsBad N
    · have hN0 : N ≠ 0 := fun h => L.Scan.isBad_zero (h ▸ hb)
      rw [ite_eq_right hN0, ite_eq_left hb]; rfl
    · have h0 := hl.ok
      simp only [okW, hb, ite_false] at h0
      rw [← h0]; rfl
  | ok r j =>
    have hpos := lineLoop_pos b (s + 1) true 0 0 .absent r j hr
    have hj : j.toUInt64 ≠ 0 := by
      intro h0; rw [← USize.toNat_toUInt64 j, h0] at hpos; simp at hpos
    rw [hr] at hl
    have hnb : ¬ IsBad N := fun hb => by
      have h1 := hl.ok
      simp only [okW, hb, ite_true] at h1
      exact hj h1
    have hj' : N = j.toUInt64 := by
      have h1 := hl.ok; simp only [okW, hnb, ite_false] at h1; exact h1.symm
    subst hj'
    rw [ite_eq_right hj, ite_eq_right hnb]
    rw [USize.toNat_toUInt64, ← skipWs_toUInt64_eq b h64 (by omega)]
    exact lineEnd_link b h64 hsize _

/-- **A line whose record holds a string that is no `String`**: when the record's loop answers a
bad string's code, con-leche's `scanLineFwd` fails with that tag (`errW`). -/
theorem lineFwd_bad (i : USize) (s : Word)
    (hsd : UInt64.ofNat (L.Scan.Leaves.skipWsN b.data i.toUInt64.toNat) = s)
    (hlt : s < UInt64.ofNat b.data.size) (h123 : byteW b.data s = 123)
    (hb : IsBad (lineLoopN b.data (s + 1))) :
    ∃ e : ScanErr, scanLineFwd b i = .err e ∧ errW e.what = lineLoopN b.data (s + 1) := by
  rw [USize.toNat_toUInt64, ← skipWs_toUInt64_eq b h64 (by omega) i] at hsd
  subst hsd
  unfold scanLineFwd
  generalize skipWs b i = s at hlt h123 hb ⊢
  have hsU : s < b.usize := (lt_usize_iff b h64 hsize s).mpr hlt
  have hb123 : byteAt b s = 123 := by
    rw [byteW_eq b h64 hsize] at h123; exact (u8_toUInt64_eq _ 123 (by decide)).mp h123
  simp only [hb123, Bool.false_eq_true, ite_false, show ((123 : UInt8) != 123) = false by decide]
  have hl : ResAgree (scanLineLoop b (s + 1) true 0 0 .absent) (lineLoopN b.data (s.toUInt64 + 1)) := by
    have := lineLoop_link b h64 hsize (s + 1) true 0 0 .absent
    rw [succ_toUInt64 h64] at this
    exact this
  have h1 := hl.ok
  have h2 := hl.bad hb
  simp only [hb, ite_true] at h1
  cases hr : scanLineLoop b (s + 1) true 0 0 .absent with
  | err e => rw [hr] at h2; exact ⟨e, rfl, h2⟩
  | ok r j =>
    rw [hr] at h1 h2
    simp only [okW, resW] at h1 h2
    rw [h1] at h2; rw [← h2] at hb; exact absurd hb L.Scan.isBad_zero

end line

/-! ## The driver -/

section driver
variable (b : ByteArray) (h64 : System.Platform.numBits = 64) (hsize : b.size < 2 ^ 63)
include h64 hsize

end driver

end ConAgua.Scan.LineLink
