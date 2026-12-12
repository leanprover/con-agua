module

import ConAgua.Arena.RecFireCore
import ConAgua.L.WordOff
import ConAgua.Arena.RefWalk
import ConAgua.Arena.WhnfCoreRefine
import ConAgua.Arena.WhnfIotaRefine3
import ConAgua.Arena.IndRecRead
import ConAgua.Arena.EtaRescueRef
import all ConAgua.Arena.WhnfM2C
public import ConAgua.Arena.WhnfM2CRefine2
import ConAgua.Arena.WhnfDeltaRefine

@[expose] public section

/-!
# `major_to_ctor`: refinements of the η arm (`m2c_eta`, `m2c_eta2`)
-/

open ConRon.Arena
open Std.WP
open scoped Lean.Order

set_option experimental.vcgen true

namespace L.Arena

theorem const_spn {m m' : Mem} (hf : MemFrame [CREC, tier1 CREC, CSLOT, tier1 CSLOT, CLP, tier1 CLP] [18, 19] m m') :
    m'.arr64 SPN = m.arr64 SPN := hf.arr SPN (by simp [tier1, CREC, CSLOT, CLP, SPN]) (by decide)

/-- A slice below the top survives a run that kept the stack. -/
theorem SpineR.ofKept {m m' : Mem} {o n : Word} {xs : Array EIdx} (h : SpineR m o n xs)
    (hk : StackKept m m') (htop : o.toNat + n.toNat ≤ (spTop m).toNat)
    (hspn : (m.arr64 SPN).size < 2 ^ 63) : SpineR m' o n xs :=
  h.keep hk.size hk.below htop hspn

section etaarm
variable (p : Prog) (hp : M2CProg' p) (hc : IotaCallees p) (hE : ErecPKept p)
include hp hc

/-- **`m2c_eta2` refines `m2cEta2T`, both outcomes** (the slice `(to, tn)` ends at the stack top). -/
theorem m2cEta2_ref (N : Nat) (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv)
    (eb d T ec ef to tn ust major : Word)
    (hT : HW T) (hec : HW ec) (hus : HW ust) (hmaj : HW major)
    (tbl : IProjTable) (targs : List EIdx) (m : Mem) (a : AState) (M : ModeMaps)
    (hS : CoreS dn m a vis fe M eb) (hecE : tbl.ctor = decI ec)
    (hef : tbl.numFields = ef.toNat) (hsp : SpineR m to tn targs.toArray) (htop : to + tn = spTop m)
    (hvus : ∃ x c, a.store.view x = some (.const c (decI ust))) :
    RefE (M2CCtxE p N) (m2cEta2E p (N + 1) m d T ec ef to tn ust major)
      (m2cEta2T d.toNat (decI T) tbl targs (decI ust) (decE major)) a
      (GrowPost decH dn m vis fe M eb ResH) := by
  unfold m2cEta2T
  rw [hecE, hef, m2cEta2E]
  rcases c5 : callW p N "eta_fab_args" [T, to, tn, major, ef] m with _ | ⟨r5, m5⟩
  · rw [liftE_none, m2cEta2E.k_eta_fab_args.none]; exact RefE.of_cls0 (by simp)
  rw [liftE_some, m2cEta2E.k_eta_fab_args.arm1]
  obtain ⟨t5, ht5, -, ok5, ⟨M5, hS5, hK5, hg5⟩, xs, res5, hsp5⟩ := triple_of_callW
    (s₀ := ⟨m, Locals.init []⟩)
    (etaFabArgs_refines p hp.toIotaProg' N _ _ dn vis fe M eb T to tn major ef targs.toArray hS hT hmaj
      hsp htop) c5
  rw [ht5] at hS5 hg5 hsp5
  have hrun5 := AM.run_of_ok _ _ ok5
  rw [res5] at hrun5
  rcases c6 : callW p N "intern_const" [ec, ust] m5 with _ | ⟨r6, m6⟩
  · rw [liftE_none, m2cEta2E.k_intern_const.none]; exact RefE.of_cls0 (by simp)
  rw [liftE_some, m2cEta2E.k_intern_const.arm1]
  obtain ⟨ok6, hD6, res6, hfr6, hh6⟩ := callW_internConst' p hp.constFind' hp.constPush'
    hp.internConst' N m5 _ hS5.arena ec ust hec hus r6 m6 c6
  have hrun6 := AM.run_of_ok _ _ ok6
  rw [res6] at hrun6
  have hS6 := hS5.of_const hD6 (Keeps.run (L.Arena.keeps_cpl_internConst _ _) hrun6) hfr6 hrun6 (by
    obtain ⟨x, c, hx⟩ := hvus
    exact hS5.den.constLs _ _ _ (etaFabArgsE_fwd hrun5 x _ (.inr ⟨_, _, rfl⟩) hx))
  have hsp6 := hsp5.of_spn (const_spn hfr6)
  rcases c7 : callW p N "mk_app_n" [r6.headD 0, r5.headD 0, r5.tail.headD 0] m6 with _ | ⟨r7, m7⟩
  · rw [liftE_none, m2cEta2E.k_mk_app_n.none]; exact RefE.of_cls0 (by simp)
  rw [liftE_some, m2cEta2E.k_mk_app_n.arm1]
  obtain ⟨ok7, hD7, res7, hfr7, hh7⟩ := callW_mkAppN' p hp.spine N m6 _ hS6.arena
    (r6.headD 0) (r5.headD 0) (r5.tail.headD 0) _ hh6 hsp6 r7 m7 c7
  have hrun7 := AM.run_of_ok _ _ ok7
  rw [res7, show xs.toArray.toList = xs from rfl,
    show decE (r6.headD 0) = decI (r6.headD 0) from rfl] at hrun7
  have hS7 := hS6.of_app hD7 (Keeps.run (keeps_cpl_mkAppN' _ _) hrun7) hfr7
  rcases c8 : callW p N "fab_scope_ok" [d, r7.headD 0, major] m7 with _ | ⟨r8, m8⟩
  · rw [liftE_none, m2cEta2E.k_fab_scope_ok.none]; exact RefE.of_cls0 (by simp)
  rw [liftE_some]
  obtain ⟨hrun8, ⟨M8, hS8, hK8, hSt8⟩, -⟩ := CoreSpec.run
    (fabScopeOk_refines' p hp.toIotaProg' hc N ⟨m7, Locals.init []⟩ _ dn vis fe M5 eb d (r7.headD 0)
      major hS7 hh7 hmaj) c8
  have hA8 : CoreAfterG dn m m8 _ vis fe M eb :=
    ⟨M8, hS8, hK5.trans hK8, hg5.trans ((L.Arena.StackKept.of_const_frame hfr6).trans
      ((StackKept.of_app_frame hfr7).trans hSt8)).toGrew⟩
  refine RefE.bind_right hrun5 (RefE.bind_right hrun6 (RefE.bind_right hrun7 (RefE.bind_right hrun8 ?_)))
  by_cases g8 : r8.headD 0 = 0
  · rw [m2cEta2E.k_fab_scope_ok.arm1 _ _ _ _ _ g8]
    simp only [L.Arena.decBool_false_of g8, Bool.false_eq_true, ↓reduceIte]
    exact RefE.ret rfl ⟨hA8, rfl, hmaj⟩
  · rw [m2cEta2E.k_fab_scope_ok.arm2 _ _ _ _ _ g8]
    simp only [L.Arena.decBool_true_of g8, ↓reduceIte]
    exact RefE.ret rfl ⟨hA8, rfl, hh7⟩

include hE in
/-- **`m2c_eta` refines `m2cEtaT`, both outcomes** (`indP` the family's record; the errors are
`m2c_pre`'s and `m2c_eta2`'s). -/
theorem m2cEta_ref (N F : Nat) (hk : KnotUpTo p N) (hnF : N ≤ F) (hn62 : N ≤ 2 ^ 62)
    (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv)
    (eb mode d T indP tq major : Word) (hm4 : mode < 4) (hebm : eb = (mode >>> 1) &&& 1)
    (hT : HW T) (hmaj : HW major) (cvT : IConstantVal) (caps : IIndCaps) (tbl : IProjTable)
    (m : Mem) (a : AState)
    (M : ModeMaps) (hS : CoreS dn m a vis fe M eb)
    (hci : decCI (erecP m) indP.toNat = some (.indInfo cvT caps)) (htbl : tblFound m tq = some tbl) :
    RefE (M2CCtxE p N) (m2cEtaE p (N + 1) m mode vis d T indP tq major)
      (m2cEtaT (coreKnot (decMode mode) (decEager mode) fe id F) d.toNat (decI T) cvT tbl (decE major)) a
      (GrowPost decH dn m vis fe M eb ResH) := by
  rw [m2cEtaE.arm1]
  have hrec := decCI_indCaps (erRdOK m) hci
  have htw := tblFound_words htbl
  have hlps : cvT.levelParams.length = (erRd m (indP + (CI.cv + CV.lpsLen))).toNat := hslice?_lenR hrec.lp
  cases N with
  | zero => rw [m2cPreE.eq_1, m2cEtaE.k_m2c_pre.none]; exact RefE.of_cls0 (by simp)
  | succ N' =>
  have hpre0 := m2cPre_ref p hp hE N' F (hk.mono (Nat.le_succ _)) (by omega) (by omega) dn vis fe eb mode
    d major hm4 hebm hmaj m a M hS
  rcases c1 : m2cPreE p (N' + 1) m mode vis d major with e1 | ⟨L, m1⟩
  · rw [m2cEtaE.k_m2c_pre.none]
    rw [c1] at hpre0
    unfold m2cEtaT
    exact fun hG => hpre0 (hG.mono (Nat.le_succ _)) _
  rw [c1] at hpre0
  obtain ⟨a1, hpre, ⟨M1, hS1, hK1, hSt1⟩, -, hhw⟩ := hpre0
  by_cases g0 : L.headD 0 = 0
  · rw [m2cEtaE.k_m2c_pre.arm1 (hc1 := g0)]
    exact RefE.ret (by unfold m2cEtaT; exact m2cPreT_none hpre g0 _)
      ⟨CoreAfter.toG ⟨M1, hS1, hK1, hSt1⟩, rfl, hmaj⟩
  rw [m2cEtaE.k_m2c_pre.arm2 (hc1 := g0)]
  obtain ⟨htm, hT2, hus⟩ := hhw g0
  obtain ⟨l, hvls, hll, -⟩ := hpre.view g0
  obtain ⟨hh0, c0, hv0⟩ := hpre.cview g0
  have hpre' := m2cPreT_some hpre g0
  refine RefE.onlySim (fun _ => m2cEtaE.k_get_app_args.none ..) (fun _ _ h => h) fun r2' m2 c2 => ?_
  obtain ⟨t2, ht2, -, hfr2, hg2, htop2, htop2', xs, hargs, hsp2⟩ := triple_of_callW
    (s₀ := ⟨m1, Locals.init []⟩) (getAppArgs_refines p hp.spine (N' + 1) _ a1 hS1.arena.base _ htm hS1.spn) c2
  rw [ht2] at hfr2 hg2 hsp2 htop2'
  have hS2 := hS1.frame_stk hfr2 (by simp) (by simp)
  have hlen : xs.length = (r2'.tail.headD 0).toNat := by simpa using hsp2.size
  have hstep : (m2cEtaT (coreKnot (decMode mode) (decEager mode) fe id F) d.toNat (decI T) cvT tbl
      (decE major)).run a =
      (if (decI (L.tail.tail.headD 0) : NIdx) = decI T ∧ xs.length = tbl.numParams ∧
          l.length = cvT.levelParams.length then
        m2cEta2T d.toNat (decI T) tbl xs (decI (L.tail.tail.tail.headD 0)) (decE major)
      else pure (decE major)).run a1 := by
    unfold m2cEtaT; rw [hpre']
    simp only [StateT.run_bind, hvls, except_ok_bind, hargs]
  have hA2 : GrowPost decH dn m vis fe M eb ResH ([major], m2) (decE major) a1 :=
    ⟨⟨M1, hS2, hK1, hSt1.toGrew.trans hg2⟩, rfl, hmaj⟩
  have hmaj' : ∀ (hn : ¬ ((decI (L.tail.tail.headD 0) : NIdx) = decI T ∧ xs.length = tbl.numParams ∧
      l.length = cvT.levelParams.length)),
      RefE (M2CCtxE p (N' + 1)) (.ok ([major], m2))
        (m2cEtaT (coreKnot (decMode mode) (decEager mode) fe id F) d.toNat (decI T) cvT tbl (decE major)) a
        (GrowPost decH dn m vis fe M eb ResH) :=
    fun hn => RefE.ret (by rw [hstep, ite_eq_right hn]; rfl) hA2
  by_cases g2 : L.tail.tail.headD 0 ≠ T
  · rw [m2cEtaE.k_get_app_args.arm1 (hc1 := g2)]
    exact hmaj' (fun e => g2 ((decI_inj_iff hT2 hT).mp e.1))
  have g2' : L.tail.tail.headD 0 = T := by simpa using g2
  simp only [_root_.L.Ind.erRd_foldN]
  by_cases g3 : r2'.tail.headD 0 ≠ erRd m (tq + (ProjTbl.numParams - 1))
  · rw [m2cEtaE.k_get_app_args.arm2 (hc1 := g2') (hc2 := g3)]
    exact hmaj' (fun e => g3 (UInt64.toNat_inj.mp (by rw [← hlen, e.2.1, htw.2.1])))
  have g3' : r2'.tail.headD 0 = erRd m (tq + (ProjTbl.numParams - 1)) := by simpa using g3
  by_cases g4 : L.tail.tail.tail.tail.headD 0 ≠ erRd m (indP + (CI.cv + CV.lpsLen))
  · rw [m2cEtaE.k_get_app_args.arm3 (hc1 := g2') (hc2 := g3') (hc3 := g4)]
    exact hmaj' (fun e => g4 (UInt64.toNat_inj.mp (by rw [← hll, e.2.2, hlps])))
  have g4' : L.tail.tail.tail.tail.headD 0 = erRd m (indP + (CI.cv + CV.lpsLen)) := by simpa using g4
  rw [m2cEtaE.k_get_app_args.arm4 (hc1 := g2') (hc2 := g3') (hc3 := g4')]
  have hcond : (decI (L.tail.tail.headD 0) : NIdx) = decI T ∧ xs.length = tbl.numParams ∧
      l.length = cvT.levelParams.length :=
    ⟨by rw [g2'], by rw [hlen, g3', htw.2.1], by rw [hll, g4', hlps]⟩
  exact RefE.tail_eq (m2cEtaE.k_m2c_eta2.none p) (fun v => m2cEtaE.k_m2c_eta2.arm1 p v.1 v.2)
    (fun h => h.mono (Nat.le_succ _)) (by rw [hstep, ite_eq_left hcond])
    (GrowPost.of_tail hK1 (hSt1.toGrew.trans hg2))
    (m2cEta2_ref p hp hc N' dn vis fe eb d T _ _ _ _ _ major hT htw.2.2.1 hus hmaj tbl xs m2 a1 M1 hS2
      htw.2.2.2.1 htw.2.2.2.2 hsp2 (by rw [htop2]; exact htop2'.symm) ⟨hh0, c0, hv0⟩)

end etaarm

end L.Arena
