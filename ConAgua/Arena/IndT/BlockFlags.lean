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
import ConAgua.Arena.IndInstallSpec.PosFreeMfr
import ConAgua.Arena.IndInstallSpec.HbFreeMfr
import ConAgua.Arena.LevelSimpRel
import ConAgua.Arena.IndInstallSpec.PartsShapeFacts
import ConAgua.Arena.CoreLevels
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
  have e : ∀ x : Word, x &&& 17 = (x &&& 1) ||| (x &&& 16) := fun x => by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt64.toNat_or, UInt64.toNat_and, UInt64.toNat_and]
    rw [show (UInt64.toNat 17) = 1 ||| 16 from by decide, show (UInt64.toNat 1) = 1 from rfl,
      show (UInt64.toNat 16) = 16 from rfl]
    exact Nat.and_or_distrib_left _ _ _
  have b1 : ∀ x : Word, x &&& 1 = 0 ∨ x &&& 1 = 1 := fun x => by
    have h : (x &&& 1).toNat = x.toNat % 2 := by
      rw [UInt64.toNat_and, show (UInt64.toNat 1) = 1 from rfl, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one x.toNat with h2 | h2
    · exact .inl (UInt64.toNat_inj.mp (by rw [h, h2]; rfl))
    · exact .inr (UInt64.toNat_inj.mp (by rw [h, h2]; rfl))
  have b16 : ∀ x : Word, x &&& 16 = 0 ∨ x &&& 16 = 16 := fun x => by
    have h : (x &&& 16).toNat = if x.toNat.testBit 4 then 2 ^ 4 else 0 := by
      rw [UInt64.toNat_and, show (UInt64.toNat 16) = 2 ^ 4 from rfl]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hb : x.toNat.testBit 4
      · rw [ite_eq_left hb, Nat.testBit_two_pow]
        by_cases hi : 4 = i
        · subst hi; simp [hb]
        · simp [hi]
      · rw [ite_eq_right hb, Nat.zero_testBit]
        by_cases hi : 4 = i
        · subst hi; simp [hb]
        · simp [hi]
    by_cases hb : x.toNat.testBit 4
    · exact .inr (UInt64.toNat_inj.mp (by rw [h, ite_eq_left hb]; rfl))
    · exact .inl (UInt64.toNat_inj.mp (by rw [h, ite_eq_right hb]; rfl))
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

/-! ## The flags slice -/

/-- The head of a flags slice decoded below the tops: the word L reads at `fo` is its first
flags, the rest decoded from `fo + 1`. -/
theorem decFL_uncons {m : Mem} {fo fl : Word} {fls : List ConLeche.IndFlags}
    (h : decFL (truncM m) fo.toNat fl.toNat = some fls) (hl : fl ≠ 0) :
    ∃ f fs, fls = f :: fs ∧ flagsOfWord (rdW (m.arr64 IW) fo) = some f ∧
      decFL (truncM m) (fo + 1).toNat (fl - 1).toNat = some fs ∧ fo.toNat < iwTop m := by
  have hT : iwTop m < 2 ^ 64 := (rdW (m.arr64 CTL) 200).toNat_lt
  obtain ⟨l, hl'⟩ : ∃ l, fl.toNat = l + 1 :=
    ⟨fl.toNat - 1, by have : fl.toNat ≠ 0 := fun h0 => hl (UInt64.toNat_inj.mp (by simpa using h0)); omega⟩
  rw [hl', decFL_succ] at h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨f, ⟨w0, hw0, hf⟩, fs, hfs, rfl⟩ := h
  obtain ⟨hlt, hw0'⟩ := truncM_iw_get hw0
  simp only [iwA, aread_apply] at hw0'
  have e0 : rdW (m.arr64 IW) fo = w0 := rdW_of_get? rfl hw0'
  have e1 : (fo + 1).toNat = fo.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  have e2 : (fl - 1).toNat = l := by rw [L.toNat_sub_one_of_ne hl, hl']; rfl
  exact ⟨f, fs, rfl, by rw [e0]; exact hf, by rw [e1, e2]; exact hfs, hlt⟩

/-- **`block_flags_agree` is the agreement of the flags slice with `f0`** on `isImpredicative`
and `hasLargeElim`. -/
theorem bfagW_ok {g : ConLeche.IndFlags} {f0 : Word} (hg : flagsOfWord f0 = some g) (n : Nat) :
    ∀ (m : Mem) (fo fl r : Word) (fls : List ConLeche.IndFlags),
    decFL (truncM m) fo.toNat fl.toNat = some fls → bfagW n m fo fl f0 = some r →
    (r != 0) = fls.all (fun f => f.isImpredicative == g.isImpredicative &&
      f.hasLargeElim == g.hasLargeElim) := by
  induction n with
  | zero => intro m fo fl r fls _ h; simp [bfagW] at h
  | succ n ih =>
  intro m fo fl r fls hd h
  by_cases hl : fl = 0
  · rw [bfagW.arm1 (hc1 := hl)] at h
    cases h
    subst hl
    have : fls = [] := by simpa [decFL] using hd.symm
    subst this; rfl
  obtain ⟨f, fs, rfl, hf, hfs, -⟩ := decFL_uncons hd hl
  have hag := flagsOfWord_agree hf hg
  by_cases hne : rdW (m.arr64 IW) fo &&& 17 ≠ f0 &&& 17
  · rw [bfagW.arm2 (hc1 := hl) (hc2 := hne)] at h
    cases h
    have : (f.isImpredicative == g.isImpredicative && f.hasLargeElim == g.hasLargeElim) = false := by
      cases e : (f.isImpredicative == g.isImpredicative && f.hasLargeElim == g.hasLargeElim)
      · rfl
      · exact absurd (hag.mpr e) hne
    simp [List.all_cons, this]
  · have heq : rdW (m.arr64 IW) fo &&& 17 = f0 &&& 17 := Classical.not_not.mp hne
    rw [bfagW.arm3 (hc1 := hl) (hc2 := heq)] at h
    rw [List.all_cons, hag.mp heq, Bool.true_and]
    exact ih m _ _ r fs hfs h

/-! ## `members_flags_check` -/

/-- **`members_flags_check` refines `membersFlagsCheck`, both outcomes**: the members' slice and
the flags slice pairwise, the memory and the twin's state unchanged. -/
theorem mfs_ref (p : Prog) {G : Prop} {pp isRec : Word} {bs : BlockShape} {b : Bool}
    (hb : (isRec != 0) = b) (n : Nat) :
    ∀ (m : Mem) (a : AState) (i mo ml fo fl : Word) (mss : List MemberShape)
      (fls : List ConLeche.IndFlags),
    decBS (truncM m) pp.toNat = some bs → (m.arr64 IW).size < 2 ^ 64 → PSlR decMS mss mo ml m →
    decFL (truncM m) fo.toNat fl.toNat = some fls → i.toNat + ml.toNat < 2 ^ 64 →
    RefE G (mfsE p n m pp isRec i mo ml fo fl)
      (ConRon.Arena.membersFlagsCheck bs b i.toNat mss fls) a (fun v _ a' => a' = a ∧ v.2 = m) := by
  induction n with
  | zero => intros; rw [mfsE.eq_1]; exact RefE.of_cls0 Err.cls_outOfFuel
  | succ n ih =>
  intro m a i mo ml fo fl mss fls hq hsz hms hfl hi
  by_cases hz : ml = 0 ∨ fl = 0
  · rw [mfsE.arm1 (hc1 := hz)]
    refine RefE.ret (y := ()) (a' := a) ?_ ⟨rfl, rfl⟩
    rcases hz with h0 | h0
    · have hlen : mss.length = ml.toNat :=
        decPL_length _ (show decPL (truncM m) _ _ _ = some mss from hms.dec)
      rw [h0] at hlen
      obtain rfl : mss = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      cases fls <;> rfl
    · subst h0
      have : fls = [] := by simpa [decFL] using hfl.symm
      subst this
      cases mss <;> rfl
  obtain ⟨hm0, hf0⟩ := not_or.mp hz
  rw [mfsE.arm2 (hc1 := hz)]
  obtain ⟨ms, mss', rfl, hmd, hms'⟩ := PSlR.uncons hms hm0 hsz
  obtain ⟨f, fs, rfl, hf, hfs, -⟩ := decFL_uncons hfl hf0
  have hml : ml.toNat ≠ 0 := fun h0 => hm0 (UInt64.toNat_inj.mp (by simpa using h0))
  have ei : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  have el := L.toNat_sub_one_of_ne hm0
  show RefE _ _ (ConRon.Arena.memberFlagsCheck bs b i.toNat ms f >>= fun _ =>
    ConRon.Arena.membersFlagsCheck bs b (i.toNat + 1) mss' fs) _ _
  refine RefE.bindE (fun _ => mfsE.k_member_flags_check.none ..) id
    (mfc_ref p hq hmd hf hb) fun ⟨u, m1⟩ _ a1 _ ⟨ha1, hm1⟩ => ?_
  simp only at ha1 hm1
  subst a1 m1
  rw [mfsE.k_member_flags_check.arm1]
  have IH := ih m a (i + 1) (mo + 1) (ml - 1) (fo + 1) (fl - 1) mss' fs hq hsz hms' hfs
    (by rw [ei, el]; omega)
  rw [ei] at IH
  exact RefE.lastE (K := mfsE.k_members_flags_check p) (f := fun v => (0, v.2)) (fun _ => rfl)
    (fun _ => rfl) id IH fun v _ a3 _ h3 => h3

/-! ## `majors_flags_check` -/

/-- A `TargetMajor` record's words that `majors_flags_check` reads: the type (word `0`), the
constructors' slice (words `6`, `7`), the member word (`8`). -/
theorem decTM_parts {m : Mem} {q : Nat} {M : TargetMajor} (h : decTM m q = some M) :
    iwH m q = some M.ind ∧ decAt m (decPL m (decCN m)) (q + 6) = some M.ctors ∧
      ∃ k, iwN m (q + 8) = some k ∧ M.member = decON k := by
  rw [decTM] at h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨ind, hind, -, -, -, -, -, -, -, -, cs, hcs, k, hk, -, -, -, -, rfl⟩ := h
  exact ⟨hind, hcs, k, hk, rfl⟩

/-- `majorsFlagsCheck`'s condition on a class's constructors. -/
def mjK (M : TargetMajor) : Bool :=
  match M.ctors with
  | [c] => c.2 == 0
  | _ => false

/-- **`majors_flags_check` refines `majorsFlagsCheck`, both outcomes**: per class outside the
block (member word `0`) the proposition's single constructor without fields rejected, at an
impredicative block a class with a projection table (`find_table`, `findTable_refines`)
rejected; the memory and the twin's state unchanged. -/
theorem mj_ref {p : Prog} (hL : CbfLook p) {G : Prop} {pp f0 vis : Word} {bs : BlockShape}
    {g : ConLeche.IndFlags} {fe : IFEnv} (hg : flagsOfWord f0 = some g) (n : Nat) :
    ∀ (m : Mem) (a : AState) (mo ml : Word) (Ms : List TargetMajor),
    decBS (truncM m) pp.toNat = some bs → (m.arr64 IW).size < 2 ^ 64 → EnvR m vis fe →
    PSlR decTM Ms mo ml m →
    RefE G (mjE p n m pp f0 vis mo ml) (ConRon.Arena.majorsFlagsCheck bs g fe Ms) a
      (fun v _ a' => a' = a ∧ v.2 = m) := by
  induction n with
  | zero => intros; rw [mjE.eq_1]; exact RefE.of_cls0 Err.cls_outOfFuel
  | succ n ih =>
  intro m a mo ml Ms hq hsz hE hMs
  by_cases hz : ml = 0
  · rw [mjE.arm1 (hc1 := hz)]
    have hlen : Ms.length = ml.toNat :=
      decPL_length _ (show decPL (truncM m) _ _ _ = some Ms from hMs.dec)
    rw [hz] at hlen
    obtain rfl : Ms = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    exact RefE.ret (y := ()) (a' := a) rfl ⟨rfl, rfl⟩
  obtain ⟨M, Ms', rfl, hMd, hMs'⟩ := PSlR.uncons hMs hz hsz
  have hMd' : decTM (truncM m) (rdW (m.arr64 IW) mo).toNat = some M := hMd
  obtain ⟨hind, hcs, k, hk, hmem⟩ := decTM_parts hMd'
  obtain ⟨hlen, hlenb, hfirst⟩ := ctorSlRd (w := rdW (m.arr64 IW) mo) (k := 6) (k1 := 7)
    (by simpa using hcs) rfl
  have r8 := rdT (a := rdW (m.arr64 IW) mo) (b := 8) (by simpa using hk)
  obtain ⟨-, hind'⟩ := iwH_truncM_some hind
  obtain ⟨hH, hdI⟩ := rd_iwH0E hind'
  obtain ⟨-, -, hpr, -⟩ := shapeKP hq
  have himp := flagsOfWord_imp hg
  -- the rest of the classes
  have hrest : RefE G (mjE.j1 p n pp f0 vis mo ml m) (ConRon.Arena.majorsFlagsCheck bs g fe Ms') a
      (fun v _ a' => a' = a ∧ v.2 = m) := by
    rw [mjE.j1.arm1]
    exact RefE.lastE (K := mjE.k_majors_flags_check p) (f := fun v => (0, v.2)) (fun _ => rfl)
      (fun _ => rfl) id (ih m a (mo + 1) (ml - 1) Ms' hq hsz hE hMs') fun v _ a3 _ h3 => h3
  -- the impredicative block's check and the rest
  have hj2 : M.member = none → RefE G (mjE.j2 p n pp f0 vis mo ml (rdW (m.arr64 IW) mo) m)
      (if g.isImpredicative = true then
        (match fe.findTable? M.ind with
         | some _ => fail (.invalid "inductive block  is impredicative (isImpredicative) and \
            nests , which has projections; an impredicative type cannot have projections")
         | none => ConRon.Arena.majorsFlagsCheck bs g fe Ms')
       else ConRon.Arena.majorsFlagsCheck bs g fe Ms') a (fun v _ a' => a' = a ∧ v.2 = m) := by
    intro _
    by_cases hi : f0 &&& 1 ≠ 0
    · rw [mjE.j2.arm1 (hc1 := hi), ite_eq_left (himp.mp hi)]
      refine RefE.onlySim (fun _ => mjE.k_find_table.none ..)
        (Q := fun r m₁ => m₁ = m ∧ fe.findTable? M.ind = tblFound m (r.headD 0) ∧
          (r.headD 0 ≠ 0 → ∃ tb, decTbl (erecP m) ((r.headD 0).toNat - 1) = some tb))
        (fun r m₁ hc => ?_) fun r m₁ ⟨hm₁, hft, hsome⟩ => ?_
      · obtain ⟨s', hs', hm', -, hft, hsome⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
          (findTable_refines p hL.ft n _ vis _ hE hH) hc
        rw [hdI] at hft
        exact ⟨hs'.symm.trans hm', hft, hsome⟩
      subst m₁
      by_cases h0 : r.headD 0 ≠ 0
      · rw [mjE.k_find_table.abort1 (hc1 := h0)]
        obtain ⟨tb, htb⟩ := hsome h0
        have : fe.findTable? M.ind = some tb := by rw [hft, tblFound, ite_eq_right h0, htb]
        rw [this]
        exact fun _ => ErrClaim.fail _ _ (by decide)
      · have h0' : r.headD 0 = 0 := Classical.not_not.mp h0
        rw [mjE.k_find_table.arm1 (hc1 := h0')]
        have : fe.findTable? M.ind = none := by rw [hft, tblFound, ite_eq_left h0']
        rw [this]
        exact hrest
    · have hi' : f0 &&& 1 = 0 := Classical.not_not.mp hi
      have : g.isImpredicative = false := by
        cases e : g.isImpredicative
        · rfl
        · exact absurd (himp.mpr e) hi
      rw [mjE.j2.arm2 (hc1 := hi'), this]
      exact hrest
  cases hmM : M.member with
  | some t =>
    have hk0 : k ≠ 0 := by rintro rfl; rw [hmem] at hmM; simp [decON] at hmM
    have h8 : rdW (m.arr64 IW) (rdW (m.arr64 IW) mo + 8) ≠ 0 := by
      rw [r8.1, Ne, ofNat_eq_zero_iff r8.2]; exact hk0
    rw [mjE.arm4 (hc1 := hz) (hc2 := h8)]
    have htw : ConRon.Arena.majorsFlagsCheck bs g fe (M :: Ms') =
        ConRon.Arena.majorsFlagsCheck bs g fe Ms' := by
      simp only [ConRon.Arena.majorsFlagsCheck, hmM]
    rw [htw]
    exact hrest
  | none =>
    have hk0 : k = 0 := by
      rw [hmem] at hmM; unfold decON at hmM
      by_cases h : k = 0
      · exact h
      · simp [h] at hmM
    have h8 : rdW (m.arr64 IW) (rdW (m.arr64 IW) mo + 8) = 0 := by
      rw [r8.1, hk0]; rfl
    have hJ := hj2 hmM
    have htw : ∀ x : Bool, (bs.isProp && mjK M) = x →
        ConRon.Arena.majorsFlagsCheck bs g fe (M :: Ms') =
          if x = true then fail (.invalid "inductive block  nests , a proposition with one \
            constructor without fields; its K-like reduction cannot be kept inside the block")
          else if g.isImpredicative = true then
            (match fe.findTable? M.ind with
             | some _ => fail (.invalid "inductive block  is impredicative (isImpredicative) and \
                nests , which has projections; an impredicative type cannot have projections")
             | none => ConRon.Arena.majorsFlagsCheck bs g fe Ms')
          else ConRon.Arena.majorsFlagsCheck bs g fe Ms' := by
      rintro x rfl
      simp only [ConRon.Arena.majorsFlagsCheck, hmM]
      rfl
    by_cases hA : rdW (m.arr64 IW) (pp + 8) ≠ 0 ∧
        rdW (m.arr64 IW) (rdW (m.arr64 IW) mo + 7) = 1
    · obtain ⟨hA1, hA2⟩ := hA
      have hP := hpr.mp hA1
      rw [hlen, ofNat_eq_one_iff hlenb] at hA2
      obtain ⟨c, hc⟩ : ∃ c, M.ctors = [c] := by
        rcases e : M.ctors with _ | ⟨c, _ | ⟨d, cs⟩⟩ <;> rw [e] at hA2 <;> simp at hA2
        exact ⟨c, rfl⟩
      obtain ⟨hnf, hnfb⟩ := hfirst c [] hc
      by_cases hB : rdW (m.arr64 IW) (rdW (m.arr64 IW) (rdW (m.arr64 IW)
          (rdW (m.arr64 IW) mo + 6)) + 1) = 0
      · rw [mjE.abort1 (hc1 := hz) (hc2 := h8) (hc3 := ⟨hA1, by rw [hlen, hc]; rfl⟩) (hc4 := hB)]
        have hc0 : c.2 = 0 := by rw [hnf, ofNat_eq_zero_iff hnfb] at hB; exact hB
        rw [htw true (by simp [mjK, hc, hP, hc0])]
        exact fun _ => ErrClaim.fail _ _ (by decide)
      · rw [mjE.arm2 (hc1 := hz) (hc2 := h8) (hc3 := ⟨hA1, by rw [hlen, hc]; rfl⟩) (hc4 := hB)]
        have hc0 : c.2 ≠ 0 := by
          intro h; apply hB; rw [hnf, h]; rfl
        rw [htw false (by simp [mjK, hc, hc0])]
        exact hJ
    · rw [mjE.arm3 (hc1 := hz) (hc2 := h8) (hc3 := hA)]
      have hx : (bs.isProp && mjK M) = false := by
        cases hP : bs.isProp
        · rfl
        · simp only [Bool.true_and]
          unfold mjK
          rcases e : M.ctors with _ | ⟨c, _ | ⟨d, cs⟩⟩
          · rfl
          · exact absurd ⟨hpr.mpr hP, by rw [hlen, e]; rfl⟩ hA
          · rfl
      rw [htw false hx]
      exact hJ

/-! ## `large_elim_flag_ok` -/

/-- The word `u64(f0 & 8 != 0) | u64(f0 & 2 != 0)` of a present flags word: `hasEta || isK`. -/
theorem etaK_word {f0 : Word} {g : ConLeche.IndFlags} (hg : flagsOfWord f0 = some g) :
    (((if f0 &&& 8 ≠ 0 then (1 : Word) else 0) ||| (if f0 &&& 2 ≠ 0 then (1 : Word) else 0)) != 0) =
      (g.hasEta || g.isK) := by
  have hE := flagsOfWord_eta hg
  have hK := flagsOfWord_isK hg
  by_cases h8 : f0 &&& 8 ≠ 0 <;> by_cases h2 : f0 &&& 2 ≠ 0
  · simp [h8, h2, hE.mp h8, hK.mp h2]
  · have : g.isK = false := by cases e : g.isK; rfl; exact absurd (hK.mpr e) h2
    simp [h8, h2, hE.mp h8, this]
  · have : g.hasEta = false := by cases e : g.hasEta; rfl; exact absurd (hE.mpr e) h8
    simp [h8, h2, hK.mp h2, this]
  · have e1 : g.isK = false := by cases e : g.isK; rfl; exact absurd (hK.mpr e) h2
    have e2 : g.hasEta = false := by cases e : g.hasEta; rfl; exact absurd (hE.mpr e) h8
    simp [h8, h2, e1, e2]

/-- **`large_elim_flag_ok`'s model refines `largeElimFlagOk`** under `StageR`, the readback cache
holding readbacks and the result sort's readback (as `bleW_ok`): the memory unchanged, the verdict
the word's. -/
theorem leoW_ok {p : Prog} (hL : CbfLook p) {vis : Word} {fe : IFEnv} {n : Nat} {m m' : Mem}
    {a : AState} {pp f0 r : Word} {bs : BlockShape} {g : ConLeche.IndFlags}
    (hg : flagsOfWord f0 = some g) (h : leoW p n m pp f0 = some (r, m')) (hS : StageR vis fe m a)
    (hq : DecB (fun m => decBS m pp.toNat) m bs) (hsrc : ShapeSrc m pp) (hrl : ReadLCOK a)
    {lv : ConLeche.Level} (hd : denoteL a.store.ls bs.resSort = some lv) :
    ∃ x a', (ConRon.Arena.largeElimFlagOk bs g).run a = .ok (x, a') ∧ StageR vis fe m a' ∧
      m' = m ∧ (r != 0) = x := by
  have hT : iwTop m < 2 ^ 64 := (rdW (m.arr64 CTL) 200).toNat_lt
  obtain ⟨hdec, hq9, -⟩ := partsShapeFacts hq hsrc
  obtain ⟨-, -, hrs32, hrse⟩ := partsShapeWords (IWGrow.refl m) hq hq9
  have hsz : (m.arr64 IW).size < 2 ^ 64 := hS.iw.iwSize
  have hle := flagsOfWord_le hg
  have himp := flagsOfWord_imp hg
  rcases n with _ | n
  · simp [leoW] at h
  by_cases h16 : f0 &&& 16 = 0
  · rw [leoW.arm1 (hc1 := h16)] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have e : g.hasLargeElim = false := by
      cases e : g.hasLargeElim
      · rfl
      · exact absurd h16 (hle.mpr e)
    exact ⟨true, a, by simp only [ConRon.Arena.largeElimFlagOk, e]; rfl, hS, rfl, rfl⟩
  have hL1 : g.hasLargeElim = true := hle.mp h16
  by_cases h1 : f0 &&& 1 ≠ 0
  · rw [leoW.arm2 (hc1 := h16) (hc2 := h1)] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨false, a, by simp only [ConRon.Arena.largeElimFlagOk, hL1, himp.mp h1]; rfl, hS, rfl, rfl⟩
  have h1' : f0 &&& 1 = 0 := Classical.not_not.mp h1
  have hI0 : g.isImpredicative = false := by
    cases e : g.isImpredicative
    · rfl
    · exact absurd (himp.mpr e) h1
  rw [leoW.arm3 (hc1 := h16) (hc2 := h1')] at h
  obtain ⟨⟨r1, m1⟩, c1, h⟩ := of_K h rfl
  obtain ⟨s1, hs1, -, hm1, hnz⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (lvNz_spec p hL.node hL.nz n _ (rdW (m.arr64 IW) (pp + 6))) c1
  simp only at hs1 hm1 hnz
  rw [hm1] at hs1; subst hs1
  have hlv := denoteL_lvR hS.check.arena.base (decI (rdW (m.arr64 IW) (pp + 6))) lv
    (by rw [hrse]; exact hd)
  rw [word_decI _ _ hrs32 |>.mpr rfl] at hlv
  have hx := nzW_ok n m _ _ lv hlv hnz
  obtain ⟨X, hrun, hcX⟩ := readLevelM_run' a bs.resSort lv hd hrl
  have hSX := hS.withReadLC X
  have htw : ∀ (y : Bool) (aY : AState),
      ((if ConLeche.Level.isNeverZero lv then pure true
        else pure (bs.k == 1 && (bs.numCtors == 0 || (bs.numCtors == 1 && (g.hasEta || g.isK)))) :
          AM Bool).run { a with caches := { a.caches with readLC := X } } = .ok (y, aY)) →
      (ConRon.Arena.largeElimFlagOk bs g).run a = .ok (y, aY) := by
    intro y aY e
    simp only [ConRon.Arena.largeElimFlagOk, hL1, hI0, Bool.false_eq_true, ite_false, ite_true,
      StateT.run_bind, hrun, except_ok_bind]
    exact e
  cases hnv : ConLeche.Level.isNeverZero lv
  · rw [hnv] at hx
    simp only [Bool.false_eq_true, ite_false] at hx
    rw [leoW.k_lv_nz.arm2 (hc1 := hx)] at h
    rcases n with _ | k
    · rw [callW_zero] at h; cases h
    obtain ⟨⟨r2, m2⟩, c2, h⟩ := of_K h rfl
    obtain ⟨s2, hs2, hm2, hnc⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
      (blockShapeNumCtorsW_spec p hL.nco hL.nc k _ pp) c2
    subst hm2
    simp only at hs2 hnc
    subst hs2
    obtain ⟨hnc', hncb⟩ := bsncW_ok k _ pp _ bs hdec (by omega)
      (fun o l h1 h2 => by have := hsrc o l h1 h2; omega) hsz hnc
    obtain ⟨hk, hkb, -, -⟩ := shapeKP (show decBS (truncM m) pp.toNat = some bs from hq)
    have ek : (UInt64.ofNat bs.k : Word) = 1 ↔ bs.k = 1 := ofNat_eq_one_iff hkb
    have e0 : (UInt64.ofNat bs.numCtors : Word) = 0 ↔ bs.numCtors = 0 := ofNat_eq_zero_iff hncb
    have e1 : (UInt64.ofNat bs.numCtors : Word) = 1 ↔ bs.numCtors = 1 := ofNat_eq_one_iff hncb
    refine ⟨_, _, htw _ _ (by simp only [hnv, Bool.false_eq_true, ite_false]; rfl), hSX, ?_⟩
    by_cases hk1 : rdW (m.arr64 IW) (pp + 1) ≠ 1
    · rw [leoW.k_block_shape_num_ctors.arm1 (hc1 := hk1)] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [hk, Ne, ek] at hk1
      simp [hk1]
    have hk1' : rdW (m.arr64 IW) (pp + 1) = 1 := Classical.not_not.mp hk1
    have hK1 : bs.k = 1 := by rw [hk, ek] at hk1'; exact hk1'
    by_cases h0 : r2.headD 0 = 0
    · rw [leoW.k_block_shape_num_ctors.arm2 (hc1 := hk1') (hc2 := h0)] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [hnc', e0] at h0
      simp [hK1, h0]
    by_cases h1 : r2.headD 0 = 1
    · rw [leoW.k_block_shape_num_ctors.arm3 (hc1 := hk1') (hc2 := h0) (hc3 := h1)] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [hnc', e1] at h1
      rw [etaK_word hg]
      simp [hK1, h1]
    · rw [leoW.k_block_shape_num_ctors.arm4 (hc1 := hk1') (hc2 := h0) (hc3 := h1)] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      rw [hnc', e0] at h0
      rw [hnc', e1] at h1
      simp [h0, h1]
  · rw [hnv] at hx
    simp only [ite_true] at hx
    rw [leoW.k_lv_nz.arm1 (hc1 := by rw [hx]; decide)] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨true, _, htw _ _ (by simp only [hnv, ite_true]; rfl), hSX, rfl, rfl⟩

/-! ## `block_flags_check` -/

/-- `blockFlagsCheck` at declared flags, its failures named: the count an internal error (class
`0`), the other four of class `1`. -/
theorem blockFlagsCheck_some (bs : BlockShape) (isRec : Bool) (Ms : List TargetMajor) (fe : IFEnv)
    {fl : List ConLeche.IndFlags} (hf : bs.flags = some fl) :
    ∃ ce1 ce2 ce3 ce4 ce5, ConRon.Arena.blockFlagsCheck bs isRec Ms fe =
      (if (fl.length != bs.k) = true then fail ce1
       else if (!(fl.all fun f => f.isImpredicative == (fl.headD default).isImpredicative &&
           f.hasLargeElim == (fl.headD default).hasLargeElim)) = true then fail ce2
       else if ((fl.headD default).isImpredicative && !bs.isProp) = true then fail ce3
       else if ((fl.headD default).hasLargeElim != bs.large) = true then fail ce4
       else ConRon.Arena.largeElimFlagOk bs (fl.headD default) >>= fun ok =>
         if (!ok) = true then fail ce5
         else ConRon.Arena.membersFlagsCheck bs isRec 0 bs.members fl >>= fun _ =>
           ConRon.Arena.majorsFlagsCheck bs (fl.headD default) fe Ms) ∧
      twinCls ce1 = 0 ∧ twinCls ce2 = 1 ∧ twinCls ce3 = 1 ∧ twinCls ce4 = 1 ∧ twinCls ce5 = 1 := by
  rw [ConRon.Arena.blockFlagsCheck.eq_1, hf]
  exact ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The declared flags of a shape record decoded below the tops**: word `9` is `0` exactly
without them, else the flags slice is at words `10`, `11`. -/
theorem shapeFlagsRd {m : Mem} {pp : Word} {bs : BlockShape} (hq : decBS (truncM m) pp.toNat = some bs) :
    (rdW (m.arr64 IW) (pp + 9) = 0 ↔ bs.flags = none) ∧ ∀ fl, bs.flags = some fl →
      decFL (truncM m) (rdW (m.arr64 IW) (pp + 10)).toNat (rdW (m.arr64 IW) (pp + 11)).toNat = some fl ∧
      (rdW (m.arr64 IW) (pp + 11)).toNat = fl.length := by
  have hf := decBS_flags hq
  simp only [decBF, bind, Option.bind_eq_some_iff] at hf
  obtain ⟨b, hb, o, ho, l, hl, hf⟩ := hf
  have b9 := rdTB (a := pp) (b := 9) (by simpa using hb)
  have r10 := rdT (a := pp) (b := 10) (by simpa using ho)
  have r11 := rdT (a := pp) (b := 11) (by simpa using hl)
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false, pure, Option.some.injEq] at hf
    refine ⟨⟨fun _ => hf.symm, fun _ => b9.2.mpr rfl⟩, fun fl h => ?_⟩
    rw [← hf] at h; cases h
  | true =>
    simp only [ite_true, Option.bind_eq_some_iff, pure, Option.some.injEq] at hf
    obtain ⟨fl0, hfl, hfe⟩ := hf
    refine ⟨⟨fun h0 => absurd (b9.2.mp h0) (by decide), fun h => by rw [← hfe] at h; cases h⟩,
      fun fl h => ?_⟩
    rw [← hfe] at h; cases h
    have hlen : fl0.length = l := by simpa using mapM_opt_length _ _ _ hfl
    rw [r10.1, r11.1, UInt64.toNat_ofNat_of_lt' r10.2, UInt64.toNat_ofNat_of_lt' r11.2]
    exact ⟨hfl, hlen.symm⟩

/-- **`block_flags_check` refines `blockFlagsCheck`, both outcomes**: nothing without declared
flags; the count against the members' (an abort of class `0`), the agreement (`bfagW_ok`), the
proposition and large-eliminator flags, `large_elim_flag_ok` (`leoW_ok`, the twin's step a
`PStep`), the members' flags (`mfs_ref`) and the classes (`mj_ref`); the memory unchanged. -/
theorem bfc_ref {p : Prog} (hL : CbfLook p) {G : Prop} {dn : NIdx → Option ConLeche.Name}
    {vis : Word} {fe : IFEnv} {env : ConLeche.Env} (n : Nat) {m : Mem} {a : AState}
    {pp isRec mo ml : Word} {bs : BlockShape} {bsP : ConLeche.BlockShape} {b : Bool}
    {Ms : List TargetMajor} (hB : BkSt dn vis fe env m a) (hq : DecB (fun m => decBS m pp.toNat) m bs)
    (hsl : ShapeSl m pp) (hdS : ConRon.Bridge.Inductives.dShape a.store bs = some bsP)
    (hb : (isRec != 0) = b) (hMs : PSlR decTM Ms mo ml m) :
    RefE G (bfcE p n m pp isRec mo ml vis) (ConRon.Arena.blockFlagsCheck bs b Ms fe) a
      (fun v _ a' => BkGo dn vis fe env m a v.2 a') := by
  rcases n with _ | n
  · rw [bfcE.eq_1]; exact RefE.of_cls0 Err.cls_outOfFuel
  have hq' : decBS (truncM m) pp.toNat = some bs := hq
  have hS := hB.c.stage
  have hsz : (m.arr64 IW).size < 2 ^ 64 := hS.iw.iwSize
  have hok := hB.c.check.state
  obtain ⟨h9, hfl⟩ := shapeFlagsRd hq'
  obtain ⟨hk, hkb, hpr, hlg⟩ := shapeKP hq'
  cases hf : bs.flags with
  | none =>
    rw [bfcE.arm1 (hc1 := h9.mpr hf)]
    refine RefE.ret (y := ()) (a' := a) (by rw [ConRon.Arena.blockFlagsCheck.eq_1, hf]; rfl)
      ⟨hB, IWGrow.refl m, ⟨hok, ConRon.Arena.Ext.refl _, rfl⟩⟩
  | some fls =>
  have h9' : rdW (m.arr64 IW) (pp + 9) ≠ 0 := fun h => by rw [h9.mp h] at hf; cases hf
  obtain ⟨hdfl, hlen⟩ := hfl fls hf
  obtain ⟨ce1, ce2, ce3, ce4, ce5, heq, h1, h2, h3, h4, h5⟩ := blockFlagsCheck_some bs b Ms fe hf
  rw [heq]
  -- `(fls.headD default)`: the first flags word, or `32`
  obtain ⟨f0w, hj, hf0⟩ : ∃ f0w, bfcE p (n + 1) m pp isRec mo ml vis =
      bfcE.j1 p n pp isRec mo ml vis (rdW (m.arr64 IW) (pp + 10)) (rdW (m.arr64 IW) (pp + 11)) f0w m ∧
      flagsOfWord f0w = some (fls.headD default) := by
    by_cases h11 : rdW (m.arr64 IW) (pp + 11) ≠ 0
    · refine ⟨_, by rw [bfcE.arm2 (hc1 := h9') (hc2 := h11)], ?_⟩
      obtain ⟨f, fs, rfl, hfw, -⟩ := decFL_uncons hdfl h11
      exact hfw
    · have h11' : rdW (m.arr64 IW) (pp + 11) = 0 := Classical.not_not.mp h11
      refine ⟨_, by rw [bfcE.arm3 (hc1 := h9') (hc2 := h11')], ?_⟩
      have : fls = [] := by
        apply List.eq_nil_of_length_eq_zero; rw [← hlen, h11']; rfl
      subst this
      exact flagsOfWord_32
  rw [hj]
  -- the count
  by_cases hc : (rdW (m.arr64 IW) (pp + 11)) ≠ rdW (m.arr64 IW) (pp + 1)
  · rw [bfcE.j1.abort1 (hc1 := hc)]
    exact RefE.of_cls0 rfl
  have hc' : (rdW (m.arr64 IW) (pp + 11)) = rdW (m.arr64 IW) (pp + 1) := Classical.not_not.mp hc
  rw [bfcE.j1.arm1 (hc1 := hc')]
  have hlk : (fls.length != bs.k) = false := by
    have : fls.length = bs.k := by
      have e := congrArg UInt64.toNat hc'
      rw [hlen, hk, UInt64.toNat_ofNat_of_lt' hkb] at e
      exact e
    simp [this]
  rw [ite_eq_right (by rw [hlk]; decide)]
  -- the agreement
  refine RefE.onlySim (fun _ => bfcE.k_block_flags_agree.none ..)
    (Q := fun r m₁ => m₁ = m ∧ (r.headD 0 != 0) = fls.all (fun f =>
      f.isImpredicative == (fls.headD default).isImpredicative && f.hasLargeElim == (fls.headD default).hasLargeElim))
    (fun r m₁ hc => ?_) fun r m₁ ⟨hm₁, hag⟩ => ?_
  · obtain ⟨s', hs', -, hm', hbf⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
      (bfagW_spec p hL n _ (rdW (m.arr64 IW) (pp + 10)) (rdW (m.arr64 IW) (pp + 11)) f0w) hc
    exact ⟨hs'.symm.trans hm', bfagW_ok hf0 n m (rdW (m.arr64 IW) (pp + 10)) (rdW (m.arr64 IW) (pp + 11)) _ fls hdfl hbf⟩
  subst m₁
  have himp := flagsOfWord_imp hf0
  have hle := flagsOfWord_le hf0
  by_cases hA : r.headD 0 = 0
  · rw [bfcE.k_block_flags_agree.abort1 (hc1 := hA)]
    have : (!(fls.all fun f => f.isImpredicative == (fls.headD default).isImpredicative &&
        f.hasLargeElim == (fls.headD default).hasLargeElim)) = true := by rw [← hag, hA]; rfl
    rw [ite_eq_left this]
    exact fun _ => ErrClaim.fail _ _ (by rw [h2]; decide)
  have hA' : (!(fls.all fun f => f.isImpredicative == (fls.headD default).isImpredicative &&
      f.hasLargeElim == (fls.headD default).hasLargeElim)) = false := by
    rw [← hag, bne_iff_ne.mpr hA]; rfl
  rw [ite_eq_right (by rw [hA']; decide)]
  -- `isImpredicative` only at a proposition
  have hIc : (f0w &&& 1 ≠ 0 ∧ rdW (m.arr64 IW) (pp + 8) = 0) ↔
      ((fls.headD default).isImpredicative && !bs.isProp) = true := by
    rw [Bool.and_eq_true, Bool.not_eq_true', ← himp, ← Bool.not_eq_true, ← hpr]
    simp
  by_cases hI : f0w &&& 1 ≠ 0 ∧ rdW (m.arr64 IW) (pp + 8) = 0
  · rw [bfcE.k_block_flags_agree.abort2 (hc1 := hA) (hc2 := hI), ite_eq_left (hIc.mp hI)]
    exact fun _ => ErrClaim.fail _ _ (by rw [h3]; decide)
  rw [ite_eq_right (fun h => hI (hIc.mpr h))]
  -- `hasLargeElim` what the recursors eliminate at
  have hLc : ((if f0w &&& 16 ≠ 0 then (1 : Word) else 0) ≠
      (if rdW (m.arr64 IW) (pp + 7) ≠ 0 then (1 : Word) else 0)) ↔
      ((fls.headD default).hasLargeElim != bs.large) = true := by
    have fx : ∀ (c : Prop) [Decidable c] (B : Bool), (c ↔ B = true) →
        (if c then (1 : Word) else 0) = bw B := by
      intro c _ B h; cases B <;> simp_all [bw]
    rw [fx _ _ hle, fx _ _ hlg]
    cases (fls.headD default).hasLargeElim <;> cases bs.large <;> decide
  by_cases hLg : (if f0w &&& 16 ≠ 0 then (1 : Word) else 0) ≠
      (if rdW (m.arr64 IW) (pp + 7) ≠ 0 then (1 : Word) else 0)
  · rw [bfcE.k_block_flags_agree.abort3 (hc1 := hA) (hc2 := hI) (hc3 := hLg), ite_eq_left (hLc.mp hLg)]
    exact fun _ => ErrClaim.fail _ _ (by rw [h4]; decide)
  rw [bfcE.k_block_flags_agree.arm1 (hc1 := hA) (hc2 := hI) (hc3 := Classical.not_not.mp hLg),
    ite_eq_right (fun h => hLg (hLc.mpr h))]
  -- `large_elim_flag_ok`
  have hrl : ReadLCOK a := hB.c.stageT.twin.readL
  obtain ⟨-, -, -, -, hsP, -, -⟩ := ConRon.Bridge.Inductives.dShape_inv hdS
  refine RefE.bindLift (fun _ => bfcE.k_large_elim_flag_ok.none ..) fun r2 m₂ hc2 => ?_
  obtain ⟨s2, hs2, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (leoW_spec p hL n _ pp f0w) hc2
  obtain ⟨x, a1, hrun, hS1, hm2, hx⟩ := leoW_ok hL hf0 hW hS hq hsl.1 hrl hsP
  obtain rfl : m = m₂ := (hs2.symm.trans hm2).symm
  refine ⟨x, a1, hrun, ?_⟩
  obtain ⟨ps, -⟩ := ConRon.Bridge.Inductives.largeElimFlagOk_run hok hB.c.check.caches.readL
    (ConRon.Bridge.Inductives.PStep.refl hok) hdS hrun
  by_cases hO : r2.headD 0 = 0
  · rw [bfcE.k_large_elim_flag_ok.abort1 (hc1 := hO)]
    have : (!x) = true := by rw [← hx, hO]; rfl
    rw [ite_eq_left this]
    exact fun _ => ErrClaim.fail _ _ (by rw [h5]; decide)
  rw [bfcE.k_large_elim_flag_ok.arm1 (hc1 := hO), ite_eq_right (by rw [← hx, bne_iff_ne.mpr hO]; decide)]
  -- the members' flags and the classes
  have hB1 : BkSt dn vis fe env m a1 := ⟨hB.c.of_pstep hS1 hB.abs ps, hB.ind, hB.abs⟩
  obtain ⟨hmd, hmb, -, -⟩ := bsAt hq hsl
  have hM := mfs_ref (G := G) p hb n m a1 0 _ _ (rdW (m.arr64 IW) (pp + 10))
    (rdW (m.arr64 IW) (pp + 11)) bs.members fls hq' hsz ⟨hmd, hmb⟩ hdfl
    (by simpa using (rdW (m.arr64 IW) (pp + 1)).toNat_lt)
  rw [show UInt64.toNat 0 = 0 from rfl] at hM
  refine RefE.bindE (fun _ => bfcE.k_members_flags_check.none ..) id hM
    fun ⟨u, m3⟩ _ a3 _ ⟨ha3, hm3⟩ => ?_
  simp only at ha3 hm3
  subst a3 m3
  rw [bfcE.k_members_flags_check.arm1]
  exact RefE.lastE (K := bfcE.k_majors_flags_check p) (f := fun v => (0, v.2)) (fun _ => rfl)
    (fun _ => rfl) id (mj_ref hL hf0 n m a1 mo ml Ms hq' hsz hS.check.env hMs)
    fun v _ a4 _ ⟨ha4, hm4⟩ => by
      subst a4
      show BkGo dn vis fe env m a v.2 a1
      rw [hm4]
      exact ⟨hB1, IWGrow.refl m, ps.toInst⟩

/-! ## `check_block_flags` and the contract -/

/-- **`check_block_flags` refines `checkBlockFlags`, both outcomes**: nothing without declared
flags, else `block_is_rec` through its contract `BirRefS` and `block_flags_check` (`bfc_ref`) at
the pass record's shape, classes and view. -/
theorem cbf_ref {p : Prog} (hL : CbfLook p) {G : Prop} {dn : NIdx → Option ConLeche.Name}
    (hbir : BirRefS G p dn) (n : Nat) {vis : Word} {env₁ : ConLeche.Env} {m : Mem} {a : AState}
    {w : Word} {q : BlockPass} {qP : ConLeche.BlockPass ConLeche.Env}
    (hB : BkSt dn vis q.env1 env₁ m a) (hq : BPassR vis q.env1 m w q)
    (hsl : ShapeSl m (rdW (m.arr64 IW) (w + 1)))
    (hqP : ConRon.Bridge.Inductives.dPass a.store env₁ q = some qP) :
    RefE G (cbfE p n m w) (ConRon.Arena.checkBlockFlags q) a
      (fun v _ a' => BkGo dn vis q.env1 env₁ m a v.2 a') := by
  rcases n with _ | n
  · rw [cbfE.eq_1]; exact RefE.of_cls0 Err.cls_outOfFuel
  obtain ⟨fe, bs, kinds, params, rd, cls, tbl⟩ := q
  obtain ⟨hdq, hBB, hw0, hsrc⟩ := hq
  dsimp only at hB hdq hw0 hsrc hqP ⊢
  have hT0 : iwTop m < 2 ^ 64 := (rdW (m.arr64 CTL) 200).toNat_lt
  have e : ∀ k : Nat, k < 11 → ∀ x : Word, x = w + UInt64.ofNat k → x.toNat = w.toNat + k :=
    fun k hk x hx => by rw [hx]; exact L.toNat_add_ofNat_of_lt _ _ (by have := hBB.1; omega)
  have hdq' : decBPass fe (truncM m) w.toNat = some ⟨fe, bs, kinds, params, rd, cls, tbl⟩ := hdq
  simp only [decBPass, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, BlockPass.mk.injEq,
    true_and] at hdq'
  obtain ⟨pw, hpw, bs, hbs0, kinds, -, params, -, rdp, -, rd, -, cls, hcls0, tbl, -, rfl, rfl, rfl,
    rfl, rfl, rfl⟩ := hdq'
  obtain ⟨-, hpP, -, -, -, -, -⟩ := ConRon.Bridge.Inductives.dPass_inv hqP
  obtain ⟨hw1, hpwb⟩ := bpWord hpw (e 1 (by decide) (w + 1) rfl)
  have hqd : DecB (fun m' => decBS m' (rdW (m.arr64 IW) (w + 1)).toNat) m bs := by
    show decBS (truncM m) (rdW (m.arr64 IW) (w + 1)).toNat = some bs
    rw [hw1, UInt64.toNat_ofNat_of_lt' hpwb]; exact hbs0
  have hcls' := bpPSl (fun q => decTM_mono q) hcls0 (hBB.2 7 (by simp)) (w := w + 7) (w1 := w + 8)
    (e 7 (by decide) _ rfl) (e 8 (by decide) _ rfl)
  obtain ⟨h9, -⟩ := shapeFlagsRd (show decBS (truncM m) (rdW (m.arr64 IW) (w + 1)).toNat = some bs from hqd)
  cases hf : bs.flags with
  | none =>
    rw [cbfE.arm1 (hc1 := h9.mpr hf)]
    refine RefE.ret (y := ()) (a' := a) (by simp only [ConRon.Arena.checkBlockFlags, hf]; rfl)
      ⟨hB, IWGrow.refl m, ⟨hB.c.check.state, ConRon.Arena.Ext.refl _, rfl⟩⟩
  | some fls =>
  have h9' : rdW (m.arr64 IW) (rdW (m.arr64 IW) (w + 1) + 9) ≠ 0 := fun h => by
    rw [h9.mp h] at hf; cases hf
  rw [cbfE.arm2 (hc1 := h9')]
  have htw : ConRon.Arena.checkBlockFlags ⟨fe, bs, kinds, params, rd, cls, tbl⟩ =
      (ConRon.Arena.blockIsRec bs >>= fun isRec => ConRon.Arena.blockFlagsCheck bs isRec cls fe) := by
    simp only [ConRon.Arena.checkBlockFlags, hf]
  rw [htw]
  refine RefE.bindE (fun _ => cbfE.k_block_is_rec.none ..) id
    (hbir n vis fe env₁ m a _ bs qP.p hB hqd hsl hpP) fun ⟨r1, m1⟩ b a1 _ ⟨hG1, hb1⟩ => ?_
  rw [cbfE.k_block_is_rec.arm1]
  have r : ∀ k, k < 11 → rdW (m1.arr64 IW) (w + UInt64.ofNat k) = rdW (m.arr64 IW) (w + UInt64.ofNat k) :=
    fun k hk => rdW_iw_grow hG1.grow (by rw [e k hk _ rfl]; have := hBB.1; omega)
  have r0 : rdW (m1.arr64 IW) w = vis := by
    have := r 0 (by decide)
    rw [show (UInt64.ofNat 0 : Word) = 0 from rfl, UInt64.add_zero] at this; rw [this, hw0]
  rw [show w + 7 = w + UInt64.ofNat 7 from rfl, show w + 8 = w + UInt64.ofNat 8 from rfl,
    r 7 (by decide), r 8 (by decide), r0]
  have x1 := hG1.inst.ext
  exact RefE.lastE (K := cbfE.k_block_flags_check p) (f := fun v => (0, v.2)) (fun _ => rfl)
    (fun _ => rfl) id
    (bfc_ref hL n hG1.st (hqd.grow (decBS_mono _) hG1.grow) (hsl.grow' hqd hG1.grow)
      (ConRon.Bridge.Inductives.dShape_ext x1 _ _ hpP) hb1 (hcls'.grow (fun q => decTM_mono q) hG1.grow))
    fun v _ a2 _ h2 => ⟨h2.st, hG1.grow.trans h2.grow, hG1.inst.trans h2.inst⟩

/-- **`check_block_flags(q)`'s contract** (`TailRef`'s `CbfRefS`): `cbf_ref` through the call, from
`block_is_rec`'s contract. -/
theorem cbfRefS_of {G : Prop} {p : Prog} {dn : NIdx → Option ConLeche.Name} (hL : CbfLook p)
    (hbir : BirRefS G p dn) (hGnv : G → closedNV p _root_.L.Checker.nvFns = true) :
    CbfRefS G p dn := by
  intro n vis env₁ m a w q qP hB hq hsl _ _ hqP
  refine RefE.mono (RefE.ofCallE (s₀ := ⟨m, Locals.init []⟩) (cbfE_spec p hL n _ w) hGnv
    (cbf_ref hL hbir n hB hq hsl hqP)) fun rm _ a' ⟨s', hm, _, hR⟩ => ?_
  rw [← hm]; exact hR

end L.Ind

end
