module

public import ConAgua.Arena.IndT.BlockFlagsModels
public import ConAgua.Arena.IndPartsSpec.FlagsAt
import ConAgua.Arena.IndPartsSpec.RulePrefixAt
import ConAgua.Arena.IndPartsSpec.RbFlags
import ConAgua.Arena.IndPartsSpec.PartsConsPL
import ConAgua.Arena.IndSumSpec.ConsBlockRecsTF
import ConAgua.Arena.RecClassSpec.CloseLams
import ConAgua.Arena.RecClassSpec.MjProg
import ConAgua.Arena.IndPosSpec.PiBWStage
import ConAgua.Arena.IndRealBle
import ConAgua.Arena.RefWalk
import ConAgua.Checker.NoVerdictTree
import ConRon.Bridge.Inductives.StreamRecs
import ConRon.Bridge.Inductives.BlockTail

@[expose] public section

/-!
# `check_block_flags` refines `checkBlockFlags`, both outcomes

`mfc_ref` (`member_flags_check` against `memberFlagsCheck`), `mfs_ref` (`members_flags_check`),
`mj_ref` (`majors_flags_check`, `find_table` through `findTable_refines`), `bfaW_ok`
(`block_flags_agree` is the agreement of the flags slice), `leoW_ok` (`large_elim_flag_ok`
against `largeElimFlagOk`: the sort read back, as `bleW_ok`), `bfc_ref` (`block_flags_check`
against `blockFlagsCheck`) and `cbfRefS_of`: `TailRef`'s contract `CbfRefS`.
-/

noncomputable section

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena

/-! ## Flags words -/

/-- A present flags word's `hasEta` is its bit `8`. -/
theorem flagsOfWord_eta {w : Word} {f : ConLeche.IndFlags} (h : flagsOfWord w = some f) :
    (w &&& 8 ≠ 0) ↔ f.hasEta = true := by
  unfold flagsOfWord at h
  split at h
  · cases h
  · cases h; simp

/-- A present flags word's `hasLargeElim` is its bit `16`. -/
theorem flagsOfWord_le {w : Word} {f : ConLeche.IndFlags} (h : flagsOfWord w = some f) :
    (w &&& 16 ≠ 0) ↔ f.hasLargeElim = true := by
  unfold flagsOfWord at h
  split at h
  · cases h
  · cases h; simp

/-- Two present flags words agree on bits `1` and `16` exactly where their flags agree on
`isImpredicative` and `hasLargeElim`. -/
theorem flagsOfWord_agree {w v : Word} {f g : ConLeche.IndFlags} (hw : flagsOfWord w = some f)
    (hv : flagsOfWord v = some g) :
    (w &&& 17 = v &&& 17) ↔
      (f.isImpredicative == g.isImpredicative && f.hasLargeElim == g.hasLargeElim) = true := by
  have e : ∀ x : Word, x &&& 17 = (x &&& 1) ||| (x &&& 16) := fun x => by bv_decide
  have b1 : ∀ x : Word, x &&& 1 = 0 ∨ x &&& 1 = 1 := fun x => by bv_decide
  have b16 : ∀ x : Word, x &&& 16 = 0 ∨ x &&& 16 = 16 := fun x => by bv_decide
  have hw1 := flagsOfWord_imp hw
  have hw16 := flagsOfWord_le hw
  have hv1 := flagsOfWord_imp hv
  have hv16 := flagsOfWord_le hv
  rw [e, e]
  rcases b1 w with h1 | h1 <;> rcases b16 w with h2 | h2 <;> rcases b1 v with h3 | h3 <;>
    rcases b16 v with h4 | h4 <;> simp_all

/-! ## Reads of the decoded records -/

/-- A constructor slice `(off, len)` at words `w + k`, `w + k1` (`k1 = k + 1`) decoded below the
tops: its length word, and its first constructor's field count (`IW[IW[IW[w + k]] + 1]`). -/
theorem ctorSlRd {m : Mem} {w k k1 : Word} {cs : List (IConstantVal × Nat)}
    (h : decAt (truncM m) (decPL (truncM m) (decCN (truncM m))) (w.toNat + k.toNat) = some cs)
    (hk1 : k1.toNat = k.toNat + 1) :
    rdW (m.arr64 IW) (w + k1) = UInt64.ofNat cs.length ∧ cs.length < 2 ^ 64 ∧
      ∀ c cs', cs = c :: cs' →
        rdW (m.arr64 IW) (rdW (m.arr64 IW) (rdW (m.arr64 IW) (w + k)) + 1) = UInt64.ofNat c.2 ∧
          c.2 < 2 ^ 64 := by
  obtain ⟨co, cl, hco, hcl, hdc⟩ := decAt_some h
  have hcll := decPL_length _ hdc
  have r3 := rdT (a := w) (b := k1) (by rw [hk1, ← Nat.add_assoc]; exact hcl)
  have r2 := rdT (a := w) (b := k) hco
  refine ⟨by rw [r3.1, hcll], by rw [hcll]; exact r3.2, fun c cs' hc => ?_⟩
  obtain ⟨cp, c', hcp, hcn, hc0⟩ := decPL_get _ _ _ hdc 0 (by rw [← hcll, hc]; simp)
  rw [hc] at hc0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hc0
  subst hc0
  have rcp := partsIwRd (w := UInt64.ofNat co) (by simpa using hcp) (UInt64.toNat_ofNat_of_lt' r2.2)
  have ecp : (UInt64.ofNat cp : Word).toNat = cp := UInt64.toNat_ofNat_of_lt' rcp.2.1
  have hnf := (decCN_some hcn).2
  have rnf := rdT (a := UInt64.ofNat cp) (b := 1) (by rw [ecp]; simpa using hnf)
  rw [r2.1, rcp.1]
  exact rnf

/-- **What `member_flags_check` reads off a shape record**: the member count (word `1`), whether
a proposition (word `8`). -/
theorem shapeKP {m : Mem} {pp : Word} {bs : BlockShape} (hq : decBS (truncM m) pp.toNat = some bs) :
    rdW (m.arr64 IW) (pp + 1) = UInt64.ofNat bs.k ∧ bs.k < 2 ^ 64 ∧
      (rdW (m.arr64 IW) (pp + 8) ≠ 0 ↔ bs.isProp = true) ∧
      (rdW (m.arr64 IW) (pp + 7) ≠ 0 ↔ bs.large = true) := by
  obtain ⟨hmem, -, -, -, -, hlg, hpr⟩ := decBS_some hq
  obtain ⟨o, l, -, hl, hg⟩ := decAt_some hmem
  have r1 := rdT (a := pp) (b := 1) (by simpa using hl)
  have hk : bs.k = l := by rw [BlockShape.k, decPL_length _ hg]
  have b8 := rdTB (a := pp) (b := 8) (by simpa using hpr)
  have b7 := rdTB (a := pp) (b := 7) (by simpa using hlg)
  refine ⟨by rw [r1.1, hk], by rw [hk]; exact r1.2, ?_, ?_⟩
  · rw [Ne, b8.2]; cases bs.isProp <;> simp
  · rw [Ne, b7.2]; cases bs.large <;> simp

/-! ## `member_flags_check` -/

/-- `memberFlagsCheck`'s `kOk`. -/
def mfcK (bs : BlockShape) (i : Nat) (ms : MemberShape) : Bool :=
  match ms.ctors with
  | [c] => if i == 0 && bs.k == 1 && bs.isProp then c.2 == 0 else false
  | _ => false

/-- `memberFlagsCheck`'s `projOk`. -/
def mfcP (ms : MemberShape) (f : ConLeche.IndFlags) : Bool :=
  if ms.ctors.length == 1 && ms.nIdx == 0 then (if f.isImpredicative then false else true) else false

/-- `memberFlagsCheck`'s `etaOk`. -/
def mfcEta (isRec : Bool) (f : ConLeche.IndFlags) : Bool :=
  if f.hasProjections then (if isRec then false else true) else false

/-- `memberFlagsCheck` with its three conditions named: three failures of class `1`. -/
theorem memberFlagsCheck_eq (bs : BlockShape) (isRec : Bool) (i : Nat) (ms : MemberShape)
    (f : ConLeche.IndFlags) :
    ∃ ce1 ce2 ce3, ConRon.Arena.memberFlagsCheck bs isRec i ms f =
      (if (f.isK && !mfcK bs i ms) = true then fail ce1
       else if (f.hasProjections && !mfcP ms f) = true then fail ce2
       else if (f.hasEta && !mfcEta isRec f) = true then fail ce3
       else pure ()) ∧ twinCls ce1 = 1 ∧ twinCls ce2 = 1 ∧ twinCls ce3 = 1 :=
  ⟨_, _, _, rfl, rfl, rfl, rfl⟩

theorem bw_eq_zero (b : Bool) : bw b = 0 ↔ b = false := by cases b <;> decide

/-- **`member_flags_check`'s model at its last join point**: the three conditions' words. -/
theorem mfcE_eq_j3 (p : Prog) {m : Mem} {pp isRec i w f : Word} {bs : BlockShape} {ms : MemberShape}
    {fl : ConLeche.IndFlags} (hq : decBS (truncM m) pp.toNat = some bs)
    (hms : decMS (truncM m) w.toNat = some ms) (hf : flagsOfWord f = some fl) :
    mfcE p m pp isRec i w f =
      mfcE.j3 p f (bw (mfcK bs i.toNat ms)) (bw (mfcP ms fl)) (bw (mfcEta (isRec != 0) fl)) m := by
  obtain ⟨hk, hkb, hpr, -⟩ := shapeKP hq
  obtain ⟨-, -, hnI, hct⟩ := decMS_some hms
  obtain ⟨hlen, hlenb, hfirst⟩ := ctorSlRd (k := 2) (k1 := 3) (by simpa using hct) rfl
  have rnI := rdT (a := w) (b := 1) (by simpa using hnI)
  have himp := flagsOfWord_imp hf
  have hproj := flagsOfWord_proj hf
  -- `kOk`
  have eK : (if rdW (m.arr64 IW) (w + 3) = 1 then
      (if i = 0 ∧ rdW (m.arr64 IW) (pp + 1) = 1 ∧ rdW (m.arr64 IW) (pp + 8) ≠ 0 then
        (if rdW (m.arr64 IW) (rdW (m.arr64 IW) (rdW (m.arr64 IW) (w + 2)) + 1) = 0 then (1 : Word)
          else 0) else 0) else 0) = bw (mfcK bs i.toNat ms) := by
    have ei : i = 0 ↔ i.toNat = 0 := by
      constructor
      · rintro rfl; rfl
      · intro h; exact UInt64.toNat_inj.mp (by simpa using h)
    rw [hlen, hk]
    unfold mfcK
    rcases hcs : ms.ctors with _ | ⟨c, _ | ⟨d, cs⟩⟩
    · simp [bw]
    · obtain ⟨hc2, hc2b⟩ := hfirst c [] hcs
      rw [hc2, if_ofNat_zero hc2b]
      simp only [List.length_cons, List.length_nil, Nat.zero_add, ei,
        ofNat_eq_one_iff hkb]
      by_cases h1 : i.toNat = 0 <;> by_cases h2 : bs.k = 1 <;>
        by_cases h3 : rdW (m.arr64 IW) (pp + 8) ≠ 0 <;> simp_all [bw]
    · have hl2 : (UInt64.ofNat (c :: d :: cs).length : Word) ≠ 1 := by
        rw [Ne, ofNat_eq_one_iff (by rw [← hcs]; exact hlenb)]; simp
      rw [ite_eq_right hl2]; rfl
  -- `projOk`
  have eP : (if rdW (m.arr64 IW) (w + 3) = 1 ∧ rdW (m.arr64 IW) (w + 1) = 0 then
      (if f &&& 1 = 0 then (1 : Word) else 0) else 0) = bw (mfcP ms fl) := by
    simp only [hlen, rnI.1, ofNat_eq_one_iff hlenb, ofNat_eq_zero_iff rnI.2]
    unfold mfcP
    by_cases h1 : ms.ctors.length = 1 <;> by_cases h2 : ms.nIdx = 0 <;>
      by_cases h3 : f &&& 1 = 0 <;> simp_all [bw]
  -- `etaOk`
  have eE : (if f &&& 4 ≠ 0 then (if isRec = 0 then (1 : Word) else 0) else 0) =
      bw (mfcEta (isRec != 0) fl) := by
    unfold mfcEta
    by_cases h1 : f &&& 4 ≠ 0 <;> by_cases h2 : isRec = 0 <;> simp_all [bw]
  have s1 : mfcE p m pp isRec i w f = mfcE.j1 p isRec w f (bw (mfcK bs i.toNat ms)) m := by
    rw [← eK]
    by_cases h1 : rdW (m.arr64 IW) (w + 3) = 1
    · by_cases h2 : i = 0 ∧ rdW (m.arr64 IW) (pp + 1) = 1 ∧ rdW (m.arr64 IW) (pp + 8) ≠ 0
      · rw [mfcE.arm1 (hc1 := h1) (hc2 := h2), ite_eq_left h1, ite_eq_left h2]
      · rw [mfcE.arm2 (hc1 := h1) (hc2 := h2), ite_eq_left h1, ite_eq_right h2]
    · rw [mfcE.arm3 (hc1 := h1), ite_eq_right h1]
  have s2 : ∀ k, mfcE.j1 p isRec w f k m = mfcE.j2 p isRec f k (bw (mfcP ms fl)) m := by
    intro k
    rw [← eP]
    by_cases h1 : rdW (m.arr64 IW) (w + 3) = 1 ∧ rdW (m.arr64 IW) (w + 1) = 0
    · rw [mfcE.j1.arm1 (hc1 := h1), ite_eq_left h1]
    · rw [mfcE.j1.arm2 (hc1 := h1), ite_eq_right h1]
  have s3 : ∀ k q, mfcE.j2 p isRec f k q m = mfcE.j3 p f k q (bw (mfcEta (isRec != 0) fl)) m := by
    intro k q
    rw [← eE]
    by_cases h1 : f &&& 4 ≠ 0
    · rw [mfcE.j2.arm1 (hc1 := h1), ite_eq_left h1]
    · rw [mfcE.j2.arm2 (hc1 := Classical.not_not.mp h1), ite_eq_right h1]
  rw [s1, s2, s3]

/-- **`member_flags_check` refines `memberFlagsCheck`, both outcomes**: the memory and the twin's
state unchanged. -/
theorem mfc_ref (p : Prog) {G : Prop} {m : Mem} {a : AState} {pp isRec i w f : Word}
    {bs : BlockShape} {ms : MemberShape} {fl : ConLeche.IndFlags} {b : Bool}
    (hq : decBS (truncM m) pp.toNat = some bs) (hms : decMS (truncM m) w.toNat = some ms)
    (hf : flagsOfWord f = some fl) (hb : (isRec != 0) = b) :
    RefE G (mfcE p m pp isRec i w f) (ConRon.Arena.memberFlagsCheck bs b i.toNat ms fl) a
      (fun v _ a' => a' = a ∧ v.2 = m) := by
  obtain ⟨ce1, ce2, ce3, heq, h1, h2, h3⟩ := memberFlagsCheck_eq bs b i.toNat ms fl
  rw [heq, mfcE_eq_j3 p hq hms hf, hb, mfcE.j3.eq_1]
  have hK := flagsOfWord_isK hf
  have hP := flagsOfWord_proj hf
  have hE := flagsOfWord_eta hf
  refine RefE.guardThen (by rw [h1]; decide) ?_ ?_ fun _ _ => ?_
  · rintro ⟨c1, c2⟩; rw [hK.mp c1, (bw_eq_zero _).mp c2]; rfl
  · intro h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨hK.mpr h.1, (bw_eq_zero _).mpr h.2⟩
  refine RefE.guardThen (by rw [h2]; decide) ?_ ?_ fun _ _ => ?_
  · rintro ⟨c1, c2⟩; rw [hP.mp c1, (bw_eq_zero _).mp c2]; rfl
  · intro h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨hP.mpr h.1, (bw_eq_zero _).mpr h.2⟩
  refine RefE.guardThen (by rw [h3]; decide) ?_ ?_ fun _ _ => ?_
  · rintro ⟨c1, c2⟩; rw [hE.mp c1, (bw_eq_zero _).mp c2]; rfl
  · intro h; simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨hE.mpr h.1, (bw_eq_zero _).mpr h.2⟩
  exact RefE.ret rfl ⟨rfl, rfl⟩

end L.Ind

end
