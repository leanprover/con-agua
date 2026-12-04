module

public import ConAgua.Arena.IndSumSpec.ConsBlockRecsTF
public import ConAgua.Arena.RecGenSpec.DecTMDecBOf
public import ConAgua.Arena.RecCheckSpec.PtrNamesWDec
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import all ConAgua.Arena.RecCheck
import ConAgua.Arena.IndSumSpec.ParamLevels
import ConAgua.Arena.IndPosSpec.RootHoles
import ConAgua.Arena.RecClassSpec.MkTMWAfr
import ConAgua.Arena.IndSumSpec.SoaW
import ConAgua.Arena.RecClassSpec.MjProg
import ConAgua.L.WordOff
import ConAgua.Arena.RecClassSpec.PiBWRoom
import ConAgua.Arena.IndRealAbsSim
import ConAgua.Arena.IndSumSpec.ConsSumCtors
import ConAgua.Arena.IndPosSpec.GgW2
public import ConAgua.Arena.RecGenSpec.ClassFeR

@[expose] public section

/-!
# RuleOutAll: `rule_out_all` refines `ConRon.Arena.ruleOutAll`

`rule_out_all(out.off, out.len)` rebuilds each generated triple `[cv, M, rhss]` as a fresh
`[cv, M', 0, 0]`, `M'` a fresh copy of `M` without constructors (`decTM_noCtors`), the slice consed
on the way out (`roaW_ok`).
-/

noncomputable section

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena

/-- **A copy of a target-major record without its constructors**, decoded below the tops: the
words of the old record (decoded below the old tops) at the new one's, words `6`, `7` zero. -/
theorem decTM_noCtors {m m' : Mem} {M q : Nat} {TM : TargetMajor} (hg : IWGrow m m')
    (hM : DecB (fun m => decTM m M) m TM) (hq : q + 13 ≤ iwTop m')
    (hw : ∀ k, k < 13 → k ≠ 6 → k ≠ 7 → ∀ a, iwA (truncM m) (M + k) = some a →
      (m'.arr64 IW)[q + k]? = some a)
    (h6 : (m'.arr64 IW)[q + 6]? = some 0) (h7 : (m'.arr64 IW)[q + 7]? = some 0) :
    DecB (fun m => decTM m q) m' { TM with ctors := [] } := by
  have hM' : decTM (truncM m) M = some TM := hM
  simp only [decTM, decAt, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, iwH, hd?, iwN,
    nat?, Option.map_eq_some_iff] at hM'
  obtain ⟨_, ⟨w0, r0, h0⟩, _, ⟨w1, r1, h1⟩, ds, ⟨_, ⟨w2, r2, rfl⟩, _, ⟨w3, r3, rfl⟩, hds⟩,
    _, ⟨w4, r4, rfl⟩, _, ⟨w5, r5, rfl⟩, cs, ⟨_, ⟨w6, -, rfl⟩, _, ⟨w7, -, rfl⟩, -⟩,
    _, ⟨w8, r8, rfl⟩, nfs, ⟨_, ⟨w9, r9, rfl⟩, _, ⟨w10, r10, rfl⟩, hnf⟩,
    pfvs, ⟨_, ⟨w11, r11, rfl⟩, _, ⟨w12, r12, rfl⟩, hpf⟩, rfl⟩ := hM'
  split at h0 <;> cases h0
  split at h1 <;> cases h1
  rename_i hI hu
  have hds' : DecB (fun m => decHL m w2.toNat w3.toNat) m' ds := DecB.grow (OMono.decHL _ _) hg hds
  have hnf' : DecB (fun m => decPL m (decNCN m) w9.toNat w10.toNat) m' nfs :=
    DecB.grow (OMono.decPL decNCN_mono _ _) hg hnf
  have hpf' : DecB (fun m => decHL m w11.toNat w12.toNat) m' pfvs := DecB.grow (OMono.decHL _ _) hg hpf
  have hct' : DecB (fun m => decPL m (decCN m) (0 : Word).toNat (0 : Word).toNat) m' [] := by
    show decPL _ _ _ _ = _; simp [decPL]
  have := decTM_decB_of (m := m') (q := q) hq (by simpa using hw 0 (by omega) (by omega) (by omega) _ (by simpa using r0))
    (hw 1 (by omega) (by omega) (by omega) _ r1) (hw 2 (by omega) (by omega) (by omega) _ r2)
    (hw 3 (by omega) (by omega) (by omega) _ (by simpa [Nat.add_assoc] using r3))
    (hw 4 (by omega) (by omega) (by omega) _ r4) (hw 5 (by omega) (by omega) (by omega) _ r5) h6 h7
    (hw 8 (by omega) (by omega) (by omega) _ r8) (hw 9 (by omega) (by omega) (by omega) _ r9)
    (hw 10 (by omega) (by omega) (by omega) _ (by simpa [Nat.add_assoc] using r10))
    (hw 11 (by omega) (by omega) (by omega) _ r11)
    (hw 12 (by omega) (by omega) (by omega) _ (by simpa [Nat.add_assoc] using r12)) hI hu hds' hct' hnf' hpf'
  exact this

/-- The lookups of `rule_out_all`. -/
structure RoaLook (p : Prog) : Prop where
  roa : p.lookup "rule_out_all" = some ruleOutAll
  alloc : p.lookup "iw_alloc" = some iwAlloc
  mkTm : p.lookup "mk_target_major" = some mkTargetMajor
  rec4 : p.lookup "rec4" = some rec4
  copy : p.lookup "iw_copy" = some iwCopy
  cons : p.lookup "sl_cons" = some slCons

/-- **`rule_out_all`'s model `roaW`** (generated). -/
l_model roa_spec (p : Prog) (hP : RoaLook p)
  fns [hP.roa ↦ roaW list]
  specs [mkTargetMajor_spec p hP.alloc hP.mkTm n, rec4_specW p hP.alloc n hP.rec4,
    slCons_specW p hP.alloc hP.copy hP.cons n]
  grind [arena_grind]

/-- **`rule_out_all` is `ruleOutAll`**: the generated triples a slice of `rec4` records decoded
below the tops; the result's records the triples without rules or constructors. -/
theorem roaW_ok {vis : Word} {fe : IFEnv} {a : AState} (n : Nat) :
    ∀ (m m' : Mem) (o l : Word) (gs : List (IConstantVal × TargetMajor × List EIdx)) (r : List Word),
    roaW n m o l = some (r, m') → StageR vis fe m a → PSlR decRR gs o l m → AbsOK m →
    StageR vis fe m' a ∧ IWGrow m m' ∧ AbsOK m' ∧
      PSlR decRR (ConRon.Arena.ruleOutAll gs) (r.headD 0) (r.tail.headD 0) m' ∧ ownC m' = ownC m := by
  induction n with
  | zero => intro m m' o l gs r h; simp [roaW] at h
  | succ n ih =>
  intro m m' o l gs r h hS hgs hA
  have hsz := hS.iw.iwSize
  by_cases hl : l = 0
  · rw [roaW.arm1 n m o l hl] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have : gs = [] := by
      have := decPL_length _ (hgs.1.get (OMono.decPL decRR_mono _ _)); rw [hl] at this
      exact List.eq_nil_of_length_eq_zero (by simpa using this)
    subst this
    exact ⟨hS, IWGrow.refl _, hA, by simpa [ConRon.Arena.ruleOutAll] using PSlR.nil decRR m, rfl⟩
  rw [roaW.arm2 n m o l hl] at h
  have hT : iwTop m < 2 ^ 64 := (rdW (m.arr64 CTL) 200).toNat_lt
  have hob := hgs.bound
  obtain ⟨g, gs', rfl, hgd, hgs'⟩ := hgs.uncons hl hsz
  obtain ⟨cvv, TM, rhss⟩ := g
  generalize ht : rdW (m.arr64 IW) o = trip at h hgd
  have hgd0 : decRR (truncM m) trip.toNat = some (cvv, TM, rhss) := hgd
  simp only [decRR, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hgd0
  obtain ⟨cvp, hcvp, cv', hcv', mp, hmp, TM', hTM', rh', -, he⟩ := hgd0
  have e1 : cv' = cvv := congrArg Prod.fst he
  have e2 : TM' = TM := congrArg (fun x => x.2.1) he
  subst e1 e2
  obtain ⟨-, hcvpm⟩ := L.Ind.iwN_truncM_some (i := trip.toNat + 0) (by simpa using hcvp)
  obtain ⟨c0, t0⟩ := rec2RdN (w := trip) (k := 0) hcvpm hsz
  obtain ⟨-, hmpm⟩ := L.Ind.iwN_truncM_some hmp
  obtain ⟨c1, t1⟩ := rec2RdN (w := trip) (k := 1) hmpm hsz
  simp only [show UInt64.ofNat 0 = (0 : Word) from rfl, show UInt64.ofNat 1 = (1 : Word) from rfl,
    UInt64.add_zero] at c0 c1
  rw [c1] at h
  generalize hMw : (UInt64.ofNat mp : Word) = Mw at h t1
  have hTMd : DecB (fun m => decTM m Mw.toNat) m TM' := by
    show decTM (truncM m) _ = _; rw [t1]; exact hTM'
  -- `mk_target_major`
  rw [mkTMW_eq] at h
  rcases h1 : posRecW m [rdW (m.arr64 IW) Mw, rdW (m.arr64 IW) (Mw + 1), rdW (m.arr64 IW) (Mw + 2),
      rdW (m.arr64 IW) (Mw + 3), rdW (m.arr64 IW) (Mw + 4), rdW (m.arr64 IW) (Mw + 5), 0, 0,
      rdW (m.arr64 IW) (Mw + 8), rdW (m.arr64 IW) (Mw + 9), rdW (m.arr64 IW) (Mw + 10),
      rdW (m.arr64 IW) (Mw + 11), rdW (m.arr64 IW) (Mw + 12)] with _ | ⟨q, m1⟩
  · rw [h1] at h; simp [roaW.k_mk_target_major] at h
  rw [h1] at h
  obtain ⟨hS1, hg1, hq1, ht1, hget1⟩ := posRecW_stage h1 hS (by simp)
  simp only [List.length_cons, List.length_nil] at ht1
  have hA1 : AFr m m1 := by
    apply mkTMW_afr (a0 := rdW (m.arr64 IW) Mw) (r := [q])
    rw [mkTMW_eq, h1]; rfl
  have hw : ∀ k, k < 13 → k ≠ 6 → k ≠ 7 → ∀ x, iwA (truncM m) (Mw.toNat + k) = some x →
      (m1.arr64 IW)[q.toNat + k]? = some x := by
    intro k hk h6 h7 x hx
    obtain ⟨hlt, hx'⟩ := truncM_iw_get hx
    simp only [iwA, aread_apply] at hx'
    have hlt' : Mw.toNat + k < 2 ^ 64 := Nat.lt_trans hlt hT
    have hrd : rdW (m.arr64 IW) (Mw + UInt64.ofNat k) = x :=
      rdW_of_get? (L.toNat_add_ofNat_of_lt _ _ hlt').symm hx'
    rw [hget1 k (by simp; omega)]
    rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals first | omega | simp_all
  have hdM := decTM_noCtors hg1 hTMd (by omega) hw (by simpa using hget1 6 (by simp))
    (by simpa using hget1 7 (by simp))
  simp only [Option.map_some, roaW.k_mk_target_major.arm1, List.headD_cons] at h
  -- `rec4`
  have htrip : trip.toNat < iwTop m := by
    have := (L.Ind.iwN_truncM_some (i := trip.toNat + 0) (by simpa using hcvp)).1; omega
  rw [rdW_iw_grow hg1 htrip, c0] at h
  rcases h2 : recW m1 4 [UInt64.ofNat cvp, q, 0, 0] with _ | ⟨r2, m2⟩
  · rw [h2] at h; simp [roaW.k_rec4] at h
  rw [h2, roaW.k_rec4.arm1] at h
  obtain ⟨hS2, hg2, hr2, hget2, ht2⟩ := recW_stage h2 hS1 rfl
  simp only [List.length_cons, List.length_nil] at ht2
  have hA2 : AFr m1 m2 := recW_afr h2
  have hdR : DecB (fun m => decRR m (r2.headD 0).toNat) m2 (cv', { TM' with ctors := [] }, []) := by
    have g0 := hget2 0 (by simp); have g1 := hget2 1 (by simp)
    have g2 := hget2 2 (by simp); have g3 := hget2 3 (by simp)
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Nat.add_zero] at g0 g1 g2 g3
    have top1 : (rdW (m1.arr64 CTL) 200).toNat = iwTop m1 := rfl
    have t : ∀ j, j < 4 → iwA (truncM m2) ((rdW (m1.arr64 CTL) 200).toNat + j) =
        (m2.arr64 IW)[(rdW (m1.arr64 CTL) 200).toNat + j]? := fun j hj => by
      rw [truncM_iw_eq (by omega)]; rfl
    have hcv2 : decCVp (truncM m2) cvp = some cv' := by
      rw [decCVp, truncM_erA]; exact (IWGrow.ext (hg1.trans hg2)).decCV (decCVp_truncM hcv')
    have hdM2 : decTM (truncM m2) q.toNat = some { TM' with ctors := [] } :=
      DecB.grow (decTM_mono _) hg2 hdM
    have hq64 : q.toNat < 2 ^ 64 := q.toNat_lt
    rw [hr2]
    show decRR (truncM m2) _ = _
    simp only [List.headD_cons, decRR, decAt, bind, Option.bind_eq_some_iff, pure, iwN, nat?]
    have u0 := t 0 (by omega); have u1 := t 1 (by omega); have u2 := t 2 (by omega); have u3 := t 3 (by omega)
    simp only [Nat.add_zero] at u0
    rw [u0, g0, u1, g1, u2, g2, u3, g3]
    have hcm : cvp % 18446744073709551616 = cvp := by simpa using t0
    simp [hcm, hcv2,
      hdM2, decHL, hslice?]
  -- the rest
  have hl0 : l.toNat ≠ 0 := fun e => hl (UInt64.toNat_inj.mp (by simpa using e))
  have hg02 := hg1.trans hg2
  rcases h3 : roaW n m2 (o + 1) (l - 1) with _ | ⟨r3, m3⟩
  · rw [h3] at h; simp [roaW.k_rule_out_all] at h
  rw [h3, roaW.k_rule_out_all.arm1] at h
  obtain ⟨hS3, hg3, hA3, hpl3, ho3⟩ := ih m2 m3 (o + 1) (l - 1) gs' r3 h3 hS2
    (hgs'.grow (fun q => decRR_mono q) hg02) (hA2 (hA1 hA))
  -- `sl_cons`
  rcases h4 : consW n m3 (r2.headD 0) (r3.headD 0) (r3.tail.headD 0) with _ | ⟨r4, m4⟩
  · rw [h4] at h; simp [roaW.k_sl_cons] at h
  rw [h4, roaW.k_sl_cons.arm1] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨hS4, hg4, hpl4, -⟩ := consW_pslr (fun q => decRR_mono q) h4 hS3 hpl3
    (hdR.grow (decRR_mono _) hg3)
  refine ⟨hS4, hg02.trans (hg3.trans hg4), consW_afr h4 hA3, by simpa [ConRon.Arena.ruleOutAll] using hpl4, ?_⟩
  rw [ownC_iw (consW_iwFrame h4), ho3, ownC_iw (recW_post h2 hS1.iw.ctl hS1.iw.iwSize rfl).2.2.2.1,
    ownC_iw (posRecW_iwFr h1)]

/-- **`rule_out_all` refines `ruleOutAll`**: the generated triples a slice of `rec4` records decoded
below the tops; the result a fresh slice of the triples without rules or constructors. -/
@[refines ConRon.Arena.ruleOutAll]
theorem ruleOutAll_refines (p : Prog) (hP : RoaLook p) (n : Nat) (s₀ : St) {vis : Word} {fe : IFEnv}
    {a : AState} (o l : Word) (gs : List (IConstantVal × TargetMajor × List EIdx))
    (hS : StageR vis fe s₀.mem a) (hgs : PSlR decRR gs o l s₀.mem) (hA : AbsOK s₀.mem) :
    ⦃fun s => s = s₀⦄ invoke p (exec p n) "rule_out_all" [o, l]
    ⦃fun r s' => LocEq s' s₀ ∧ StageR vis fe s'.mem a ∧ IWGrow s₀.mem s'.mem ∧ AbsOK s'.mem ∧
      PSlR decRR (ConRon.Arena.ruleOutAll gs) (r.headD 0) (r.tail.headD 0) s'.mem ∧
      ownC s'.mem = ownC s₀.mem; ⊤⦄ :=
  triple_post (roa_spec p hP n s₀ o l) fun _ _ ⟨hl, hm⟩ => ⟨hl, roaW_ok n _ _ _ _ _ _ hm hS hgs hA⟩

end L.Ind

end
