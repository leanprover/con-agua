module

import ConAgua.Arena.RecLayout.CapsDec
import ConAgua.Arena.RecFireEnv
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.Arena.DerRel
import ConAgua.Arena.RefWalk
import ConAgua.Arena.WhnfCoreProj
import ConAgua.Arena.WhnfCoreRefine
import ConAgua.Checker.NoVerdictTree
import ConAgua.L.ModelGen
public import ConAgua.Arena.WhnfIotaRecRefine
import all ConAgua.Arena.WhnfIotaRec
import all ConAgua.Arena.WhnfIota
import ConAgua.Arena.IotaCase3Ref
import ConAgua.L.WordOff
import ConAgua.Arena.DefEqMid
import ConAgua.Arena.RecLayout.CIDec

@[expose] public section

/-!
# `iota_rec_at`'s pieces, part 2: the certificate family, the fire, the major, the recursor

`iota_rec_fam`, `iota_rec_fire2`, `iota_rec_fire`, `iota_rec_major`, `iota_rec_c` and the top
`iota_rec_at`, each by its word-level model and a refinement in `CoreSpec` shape
(`WhnfIotaRecRefine.lean` has the twin's blocks and the inner pieces).
-/

open ConRon.Arena
open Std.WP
open scoped Lean.Order

set_option experimental.vcgen true

namespace L.Arena

/-! ## The stored facts: `rec_fire_level_count`, `iota_no_cert` -/

/-- **`rec_fire_level_count`'s model** (read-only, no callee). -/
l_model rflcW_spec (p : Prog) (hp : p.lookup "rec_fire_level_count" = some recFireLevelCountL)
  fns [hp ↦ rflcW ro]
  grind [arena_grind]

/-- **`iota_no_cert`'s model**: one `env_find`, the family record's words. -/
l_model incW_spec (p : Prog) (hp : p.lookup "iota_no_cert" = some iotaNoCertL)
  fns [hp ↦ incW]
  specs [callW_spec p n "env_find"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specT, evalE_tld, tld, evalE_tagE, evalE_idxAE, evalE_idxGE]

/-- **`rec_fire_level_count` refines `recFireLevelCount`** at a decoded rule and constructor: the
fire kind word `rl + Rule.fire`, the stored level list's length `rl + Rule.lvlsLen`, the constructor's level count
`ctorP + (CI.cv + CV.lpsLen)`. -/
@[refines ConRon.Arena.recFireLevelCount]
theorem rflc_count {m : Mem} {rl ctorP : Word} {rule : IRecRule} {cvj : IConstantVal} {np nf : Nat}
    {fam : NIdx} (hrule : decRule (erecP m) rl.toNat = some rule)
    (hci : decCI (erecP m) ctorP.toNat = some (.ctorInfo cvj np nf fam)) :
    rflcW m (erRd m (rl + Rule.fire)) (erRd m (rl + Rule.lvlsLen)) (erRd m (ctorP + (CI.cv + CV.lpsLen))) =
      some (if erRd m (rl + Rule.fire) = 0 then erRd m (ctorP + (CI.cv + CV.lpsLen)) else erRd m (rl + Rule.lvlsLen)) ∧
    recFireLevelCount rule cvj.levelParams =
      (if erRd m (rl + Rule.fire) = 0 then erRd m (ctorP + (CI.cv + CV.lpsLen)) else erRd m (rl + Rule.lvlsLen)).toNat := by
  refine ⟨by unfold rflcW; split <;> simp_all, ?_⟩
  obtain ⟨-, -, -, hlen, -, -⟩ := decCV_rd_ci (p := ctorP) (erRdOK m) (decCI_ctorInfo_iff.mp hci).2.1
  rcases decRule_fireE (erRdOK m) hrule with ⟨h0, hpl⟩ | ⟨h0, lvls, hk, hsl⟩
  · simp only [recFireLevelCount, hpl, h0, ↓reduceIte, hlen]
  · rw [ite_eq_right h0]
    rcases hk with hk | ⟨pins, hk⟩ <;> simp only [recFireLevelCount, hk] <;> exact hslice?_lenR hsl

/-- **`iota_no_cert` as a run**: the memory unchanged; the answer word is the twin's
`iotaNoCert` at the family handle `T` and the count `nn`. -/
theorem inc_ok (p : Prog) (hp : IotaProg' p) {n : Nat} {dn : NIdx → Option ConLeche.Name} {m : Mem}
    {a : AState} {vis : Word} {fe : IFEnv} {M : ModeMaps} {eb : Word} (hS : CoreS dn m a vis fe M eb)
    {isK T nn : Word} (hT : HW T) {r : Word} {m' : Mem}
    (h : incW p n m vis isK T nn = some (r, m')) :
    m' = m ∧ (r ≠ 0 ↔ iotaNoCert fe (isK != 0) (decI T) nn.toNat = true) := by
  cases n with
  | zero => simp [incW] at h
  | succ n =>
  simp only [incW] at h
  by_cases hK : isK ≠ 0
  · rw [ite_eq_left hK] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by simp [iotaNoCert, hK]⟩
  rw [ite_eq_right hK] at h
  have hK' : (isK != 0) = false := by simpa using hK
  rcases c4 : callW p n "env_find" [T, vis] m with _ | ⟨r₄, m₄⟩
  · rw [c4] at h; simp [incW.k_env_find] at h
  rw [c4] at h
  obtain ⟨t₄, ht₄, hm₄, -, hfind, hdec⟩ := triple_of_callW
    (envFind_refines p hp.envrow hp.baserow hp.envfind n ⟨m, Locals.init []⟩ vis _ hS.env hT) c4
  have e4 : m = m₄ := hm₄.symm.trans ht₄
  subst e4
  simp only [incW.k_env_find] at h
  by_cases h0 : r₄.headD 0 = 0
  · rw [ite_eq_left h0] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hnone : fe.find? (decI T) = none := by rw [hfind]; simp only [envFound, h0, ↓reduceIte]
    exact ⟨rfl, by simp [iotaNoCert, hK', hnone]⟩
  rw [ite_eq_right h0] at h
  obtain ⟨ci, hci4⟩ := hdec h0
  have hf' : fe.find? (decI T) = some ci := by
    rw [hfind]; simp only [envFound, h0, ↓reduceIte]; exact hci4
  have hk := decCI_ind_rd (erRdOK m) hci4
  by_cases k3 : erRd m (r₄.tail.headD 0) ≠ 3
  · rw [ite_eq_left (by simpa [erRd] using k3)] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    simp only [iotaNoCert, hK', hf', Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false,
      false_iff]
    cases ci <;> first | exact absurd rfl (hk.2 k3 _ _) | simp
  rw [ite_eq_right (by simpa [erRd] using k3)] at h
  obtain ⟨cvT, caps, rfl⟩ := hk.1 (Classical.not_not.mp k3)
  obtain ⟨-, -, hnz, -⟩ := decCI_indInfo_rd (erRdOK m) hci4
  obtain ⟨-, -, -, hlen, -, -⟩ := decCV_rd_ci (erRdOK m) (decCI_indInfo_iff.mp hci4).2.1
  simp only [erRd] at hnz hlen
  generalize r₄.tail.headD 0 = q at *
  by_cases g : rdW (m.arr64 (tierA EREC ((q + (CI.indCaps + Caps.neverZero)) >>> 40)))
      (q + (CI.indCaps + Caps.neverZero) &&& 1099511627775) = 0
  · rw [ite_eq_left g] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by simp [iotaNoCert, hK', hf', hnz, g]⟩
  rw [ite_eq_right g] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨rfl, ?_⟩
  by_cases e : rdW (m.arr64 (tierA EREC ((q + (CI.cv + CV.lpsLen)) >>> 40))) (q + (CI.cv + CV.lpsLen) &&& 1099511627775) = nn
  · simp [iotaNoCert, hK', hf', hnz, g, hlen, e]
  · have e' : ¬ (rdW (m.arr64 (tierA EREC ((q + (CI.cv + CV.lpsLen)) >>> 40))) (q + (CI.cv + CV.lpsLen) &&& 1099511627775)).toNat =
        nn.toNat := fun h' => e (UInt64.toNat_inj.mp h')
    simp [iotaNoCert, hK', hf', hnz, g, hlen, e, e']

/-! ## `iota_rec_fam(mode, vis, d, us, recP, so, usj, ctorP, rl, mo, mn)` -/

/-- **`iota_rec_fam` refines the certificate family, both outcomes**: the errors are
`iota_case3_at`'s and `iota_rec_vck`'s. -/
theorem fam_ref (p : Prog) (hp : IotaRecProg' p) (hc : IotaCallees p)
    (hw : WhnfCallees p) (hEI : ErecKeptInst p) (hER : ErecKeptRec p) (hEK : ErecKeptKnot p)
    (n : Nat) (hk : KnotUpTo p n) (F : Nat) (hnF : n ≤ F) (hn62 : n ≤ 2 ^ 62)
    (s₀ : St) (a₀ : AState) (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv)
    (MM : ModeMaps) (eb mode d us recP so usj ctorP rl mo mn sn : Word) (lps : List NIdx)
    (rule : IRecRule) (cvj : IConstantVal) (np nf : Nat) (args margs : Array EIdx)
    (hS : CoreS dn s₀.mem a₀ vis fe MM eb) (hm4 : mode < 4) (hebm : eb = (mode >>> 1) &&& 1)
    (hus : HW us) (husj : HW usj)
    (hlps : hslice? (erecP s₀.mem) (erRd s₀.mem (recP + (CI.cv + CV.lpsOff))).toNat
      (erRd s₀.mem (recP + (CI.cv + CV.lpsLen))).toNat = some lps)
    (hrule : decRule (erecP s₀.mem) rl.toNat = some rule)
    {fam : NIdx} (hci : decCI (erecP s₀.mem) ctorP.toNat = some (.ctorInfo cvj np nf fam))
    (hfe : FireEnv fe lps rule cvj)
    (hsa : SpineR s₀.mem so sn args) (hsat : so.toNat + sn.toNat ≤ (spTop s₀.mem).toNat)
    (hmI : (erRd s₀.mem (recP + CI.recMajor)).toNat + 1 = sn.toNat)
    (hsm : SpineR s₀.mem mo mn margs) (hsmt : mo + mn = spTop s₀.mem)
    (hcpm : np ≤ mn.toNat) :
    RefE (FamG p n) (irFamE p (n + 1) s₀.mem mode vis d us recP so usj ctorP rl mo mn)
      (iotaRecFamT (decMode mode) (coreKnot (decMode mode) (decEager mode) fe id F) fe d.toNat (erRd s₀.mem (recP + CI.recIsK) != 0) fam
        (erRd s₀.mem (recP + CI.recMajor)).toNat (erRd s₀.mem (recP + CI.recPrefix)).toNat np lps
        (decI us) args.toList (decI usj) cvj rule margs.toList) a₀
      (CorePost decBool dn s₀.mem vis fe MM eb ResH) := by
  simp only [irFamE]
  have hspn := hS.spn
  have hfc := fireCore_of hS hrule hci hfe
  have hld := lpsDen_of hS hfe
  have hmsz : (mo + mn).toNat = mo.toNat + mn.toNat := by
    have := hsm.bound; rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  unfold iotaRecFamT
  rw [decMode_verified mode hm4]
  by_cases hv : mode &&& 1 ≠ 0
  · rw [ite_eq_left hv, ite_eq_left (by simpa using hv)]
    exact RefE.ret rfl (CorePost.ret hS rfl (by show HW (1 : Word); unfold HW; decide))
  rw [ite_eq_right hv, ite_eq_right (by simpa using hv)]
  -- the stored facts (`iotaNoCert`)
  have hk4 : erRd s₀.mem ctorP = 4 := Classical.byContradiction fun h =>
    (decCI_ctorR (erRdOK s₀.mem) hci).2 h _ _ _ _ rfl
  obtain ⟨cv', he, hfw⟩ := (decCI_ctorR (erRdOK s₀.mem) hci).1 hk4
  simp only [IConstantInfo.ctorInfo.injEq] at he
  obtain ⟨-, -, -, rfl⟩ := he
  obtain ⟨hW0, hcnt⟩ := rflc_count hrule hci
  rcases c0 : callW p n "rec_fire_level_count" [erRd s₀.mem (rl + Rule.fire), erRd s₀.mem (rl + Rule.lvlsLen),
      erRd s₀.mem (ctorP + (CI.cv + CV.lpsLen))] s₀.mem with _ | ⟨r0, m0⟩
  · erw [c0, liftE_none, irFamE.k_rec_fire_level_count.none]; exact RefE.of_cls0 (by simp)
  erw [c0, liftE_some, irFamE.k_rec_fire_level_count.arm1]
  obtain ⟨t0, ht0, -, hm0, hr0⟩ := triple_of_callW
    (rflcW_spec p hp.recFireLevelCount n ⟨s₀.mem, Locals.init []⟩ _ _ _) c0
  have em0 : m0 = s₀.mem := ht0.symm.trans hm0
  subst em0
  rw [hW0] at hr0
  have hr0' := (Option.some.inj hr0).symm
  rcases c1 : callW p n "iota_no_cert" [vis, erRd s₀.mem (recP + CI.recIsK), erRd s₀.mem (ctorP + CI.ctorInduct),
      r0.headD 0] s₀.mem with _ | ⟨r1, m1⟩
  · erw [c1, liftE_none, irFamE.k_iota_no_cert.none]; exact RefE.of_cls0 (by simp)
  erw [c1, liftE_some]
  obtain ⟨t1, ht1, -, hW1⟩ := triple_of_callW
    (incW_spec p hp.iotaNoCert n ⟨s₀.mem, Locals.init []⟩ _ _ _ _) c1
  obtain ⟨em1, hnc⟩ := inc_ok p hp.toIotaProg' hS hfw hW1
  have em1' : m1 = s₀.mem := ht1.symm.trans em1
  subst em1'
  rw [hr0', ← hcnt] at hnc
  by_cases g1 : r1.headD 0 ≠ 0
  · erw [irFamE.k_iota_no_cert.arm1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g1]
    rw [ite_eq_left (hnc.mp g1)]
    exact RefE.ret rfl (CorePost.ret hS rfl (by show HW (1 : Word); unfold HW; decide))
  erw [irFamE.k_iota_no_cert.arm2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by simpa using g1)]
  rw [ite_eq_right (fun h => g1 (hnc.mpr h))]
  -- the comparand levels
  refine RefE.bindLift (fun _ => rfl) fun rv m1 c1 => ?_
  obtain ⟨hrun1, ⟨M1, hS1, hK1, hSt1⟩, hr1⟩ := CoreSpec.run
    (hc.recFireLevels n ⟨s₀.mem, Locals.init []⟩ a₀ dn vis fe MM eb _ _ _ _ _ us _ _ rule lps
      cvj.levelParams hS hus hlps hld hfc) c1
  have k1 := hER.all (by simp [iotaKeptFns]) c1
  refine ⟨_, _, hrun1, ?_⟩
  simp only [irFamE.k_rec_fire_levels, erRd_congr k1.1 k1.2.1]
  cases n with
  | zero => exact RefE.callE_zero (fun _ => rfl)
  | succ N =>
  -- case 3
  refine RefE.bindRun (s₀ := ⟨m1, Locals.init []⟩) (fun _ => rfl)
    (ic3E_spec p hp.iotaCase3At hp.formerNeverZeroAt hp.formerSortLoop (N + 1) ⟨m1, Locals.init []⟩
      mode vis (erRd s₀.mem (recP + CI.recIsK)) (erRd s₀.mem (ctorP + CI.ctorInduct)) (rv.headD 0))
    (fun hG => hG.nv) (fun hG => hG.knot.mono (Nat.le_succ _))
    (ic3_ref p hp.toIotaProg4 (hp.fnzaProg hw.instLP hc.inst1) N F (hk.mono (Nat.le_succ _)) (by omega)
      (by omega) dn vis fe eb mode hm4 hebm m1 _ M1 _ _ _ hS1 hfw hr1)
    fun r3 s2 _ a2 c2 _ _ hP => ?_
  obtain ⟨⟨M2, hS2, hK2, hSt2⟩, hr3, -⟩ := hP
  have k2 := erecKeep_trans (hER.all (by simp [iotaKeptFns]) (callW_of_callE c2)) k1
  have hSt12 := hSt1.trans hSt2
  dsimp only [irFamE.k_iota_case3_at]
  subst hr3
  refine RefE.retIf L.Arena.decBool_false_of (fun h => by simpa [decBool] using h)
    (fun _ => ⟨⟨M2, hS2, hK1.trans hK2, hSt12⟩, rfl, by show HW (1 : Word); unfold HW; decide⟩) fun g0 _ => ?_
  have hsa2 := hsa.keep hSt12.size hSt12.below hsat hspn
  have hsat2 : so.toNat + sn.toNat ≤ (spTop s2.mem).toNat := by rw [hSt12.1]; exact hsat
  have hsm2 := hsm.keep hSt12.size hSt12.below (by rw [← hsmt, hmsz]; exact Nat.le_refl _) hspn
  have hsmt2 : mo + mn = spTop s2.mem := by rw [hSt12.1]; exact hsmt
  have hvk := vck_ref p hp hc hw hEI hER hEK N (hk.mono (by omega)) F (by omega) (by omega)
    ⟨s2.mem, Locals.init []⟩ _ dn vis fe M2 eb mode d us recP so usj ctorP rl mo mn (rv.headD 0) sn lps rule
    cvj np nf args margs hS2 hm4 hebm hus husj hr1
  rw [k2.2.2.1, k2.2.2.2] at hvk
  rw [← bind_pure (iotaRecVckT _ _ _ _ _ _ _ _ _ _ _ _ _ _)]
  refine RefE.bindRun (s₀ := ⟨s2.mem, Locals.init []⟩) (fun _ => rfl)
    (vckE_spec p hp.vck (N + 1) ⟨s2.mem, Locals.init []⟩ mode vis d us recP so usj ctorP rl mo mn (rv.headD 0))
    (fun hG => hG.nv) (fun hG => hG.mono (by omega)) (hvk hlps hrule hci hsa2 hsat2 hmI hsm2 hsmt2 hcpm)
    fun rk s3 _ a3 _ _ _ ⟨⟨M3, hS3, hK3, hSt3⟩, hr3, hv3⟩ => ?_
  exact RefE.ret rfl ⟨⟨M3, hS3, hK1.trans (hK2.trans hK3), hSt12.trans hSt3⟩, hr3, hv3⟩

/-- **`iota_rec_fam` refines the certificate family** (`fam_ref`'s ok half). -/
theorem iotaRecFam_refines' (p : Prog) (hp : IotaRecProg' p) (hc : IotaCallees p)
    (hw : WhnfCallees p) (hEI : ErecKeptInst p) (hER : ErecKeptRec p) (hEK : ErecKeptKnot p) :
    ∀ (n : Nat), KnotUpTo p n → ∀ (F : Nat), n ≤ F → n ≤ 2 ^ 62 →
    ∀ (s₀ : St) (a₀ : AState) (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv)
    (MM : ModeMaps) (eb mode d us recP so usj ctorP rl mo mn sn : Word) (lps : List NIdx)
    (rule : IRecRule) (cvj : IConstantVal) (np nf : Nat) (fam : NIdx) (args margs : Array EIdx),
    CoreS dn s₀.mem a₀ vis fe MM eb → mode < 4 → eb = (mode >>> 1) &&& 1 → HW us → HW usj →
    hslice? (erecP s₀.mem) (erRd s₀.mem (recP + (CI.cv + CV.lpsOff))).toNat
      (erRd s₀.mem (recP + (CI.cv + CV.lpsLen))).toNat = some lps →
    decRule (erecP s₀.mem) rl.toNat = some rule →
    decCI (erecP s₀.mem) ctorP.toNat = some (.ctorInfo cvj np nf fam) →
    FireEnv fe lps rule cvj →
    SpineR s₀.mem so sn args → so.toNat + sn.toNat ≤ (spTop s₀.mem).toNat →
    (erRd s₀.mem (recP + CI.recMajor)).toNat + 1 = sn.toNat →
    SpineR s₀.mem mo mn margs → mo + mn = spTop s₀.mem → np ≤ mn.toNat →
    CoreSpec p (n + 1) "iota_rec_fam" [mode, vis, d, us, recP, so, usj, ctorP, rl, mo, mn]
      (iotaRecFamT (decMode mode) (coreKnot (decMode mode) (decEager mode) fe id F) fe d.toNat (erRd s₀.mem (recP + CI.recIsK) != 0) fam
        (erRd s₀.mem (recP + CI.recMajor)).toNat (erRd s₀.mem (recP + CI.recPrefix)).toNat np lps
        (decI us) args.toList (decI usj) cvj rule margs.toList) decBool s₀ a₀ dn vis fe MM eb :=
  fun n hk F hnF hn62 s₀ a₀ dn vis fe MM eb mode d us recP so usj ctorP rl mo mn sn lps rule cvj np nf _fam
      args margs hS hm4 hebm hus husj hlps hrule hci hfe hsa hsat hmI hsm hsmt hcpm =>
    RefE.coreSpec (irFamE_spec p hp.fam (n + 1) s₀ mode vis d us recP so usj ctorP rl mo mn)
      (fam_ref p hp hc hw hEI hER hEK n hk F hnF hn62 s₀ a₀ dn vis fe MM eb mode d us recP so usj ctorP
        rl mo mn sn lps rule cvj np nf args margs hS hm4 hebm hus husj hlps hrule hci hfe hsa hsat hmI
        hsm hsmt hcpm)

/-! ## `mk_app_n`, `mk_app_n_from` as runs -/

theorem irCallW_mkAppN (p : Prog) (hp : SpineProg p) (n : Nat) (m : Mem) (a : AState)
    (hD : ArenaD m a) (f o k : Word) (xs : Array EIdx) (hf : HW f) (hx : SpineR m o k xs)
    (r : List Word) (m' : Mem) (h : callW p n "mk_app_n" [f, o, k] m = some (r, m')) :
    (mkAppN (decE f) xs.toList).run a = .ok (decE (r.headD 0), AM.st (mkAppN (decE f) xs.toList) a) ∧
    ArenaD m' (AM.st (mkAppN (decE f) xs.toList) a) ∧
    MemFrame [AREC, ASLOT, ADER, tier1 AREC, tier1 ASLOT, tier1 ADER] [4, 5] m m' ∧ HW (r.headD 0) := by
  obtain ⟨s', rfl, -, hok, hD', hres, hfr⟩ := triple_of_callW
    (mkAppN_refines' p hp.mkn hp.derb hp.appf hp.appp hp.appi hp.mkapp n ⟨m, Locals.init []⟩ a hD f o
      k xs hx) h
  obtain ⟨s'', hm, -, hW⟩ := triple_of_callW (mkAppNL_spec p hp.derb hp.appf hp.appp hp.appi
    hp.mkapp hp.mkn n ⟨m, Locals.init []⟩ f o k) h
  have hrun := AM.run_of_ok _ _ hok
  rw [hres] at hrun
  rw [hm] at hW
  exact ⟨hrun, hD', hfr, mkAppNFromW_hw k.toNat m a f o k 0 (by simp) hD hf _ _ hW⟩

theorem irCallW_mkAppNFrom (p : Prog) (hp : SpineProg p) (n : Nat) (m : Mem) (a : AState)
    (hD : ArenaD m a) (f o k i : Word) (xs : Array EIdx) (hf : HW f) (hx : SpineR m o k xs)
    (hik : i.toNat ≤ k.toNat) (r : List Word) (m' : Mem)
    (h : callW p n "mk_app_n_from" [f, o, k, i] m = some (r, m')) :
    (mkAppNFrom (decE f) xs i.toNat).run a =
      .ok (decE (r.headD 0), AM.st (mkAppNFrom (decE f) xs i.toNat) a) ∧
    ArenaD m' (AM.st (mkAppNFrom (decE f) xs i.toNat) a) ∧
    MemFrame [AREC, ASLOT, ADER, tier1 AREC, tier1 ASLOT, tier1 ADER] [4, 5] m m' ∧ HW (r.headD 0) := by
  obtain ⟨s', rfl, -, hok, hD', hres, hfr⟩ := triple_of_callW
    (mkAppNFrom_refines' p hp.mknf hp.derb hp.appf hp.appp hp.appi hp.mkapp n ⟨m, Locals.init []⟩ a hD
      f o k i xs hx hik) h
  obtain ⟨s'', hm, -, hW⟩ := triple_of_callW (mkAppNFromL_spec p hp.derb hp.appf hp.appp hp.appi
    hp.mkapp hp.mknf n ⟨m, Locals.init []⟩ f o k i) h
  have hrun := AM.run_of_ok _ _ hok
  rw [hres] at hrun
  rw [hm] at hW
  exact ⟨hrun, hD', hfr, mkAppNFromW_hw _ m a f o k i rfl hD hf _ _ hW⟩

theorem mkAppN_append (f : EIdx) : ∀ (xs ys : List EIdx),
    mkAppN f (xs ++ ys) = (do let g ← mkAppN f xs; mkAppN g ys)
  | [], ys => by simp [mkAppN]
  | x :: xs, ys => by
    simp only [List.cons_append, mkAppN, bind_assoc]
    congr 1; funext g; exact mkAppN_append g xs ys

/-! ## `iota_rec_fire2(mode, vis, d, c, us, recP, so, usj, ctorP, rl, mo, mn)` -/

/-- The leading-argument count of `iota_rec_fire2`: `rP`, at most the spine's `mI + 1` (the
twin's `args.take rP`). -/
def rpLen (mI rP : Word) : Word := rP - (rP - mI - 1) * Cmp.ult.evalW mI rP

theorem rpLen_toNat (mI rP : Word) : (rpLen mI rP).toNat = min rP.toNat (mI.toNat + 1) := by
  unfold rpLen Cmp.evalW
  by_cases h : mI < rP
  · have : Cmp.ult.eval mI rP = true := by simp [Cmp.eval, h]
    rw [ite_eq_left this, UInt64.mul_one]
    have h' := UInt64.lt_iff_toNat_lt.mp h
    have e1 : (rP - mI).toNat = rP.toNat - mI.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt h)
    have e2 : (rP - mI - 1).toNat = rP.toNat - mI.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e1]; simp; omega), e1]; simp
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, e2]; omega), e2]
    omega
  · have : Cmp.ult.eval mI rP = false := by simp [Cmp.eval, h]
    rw [ite_eq_right (by simp [this]), UInt64.mul_zero, UInt64.sub_zero]
    have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h)
    omega

/-- **`eidx_copy_upto`'s model** (generated): its loop `ecuW.loop1`. -/
l_model eidxCopy_spec (p : Prog) (hp : p.lookup "eidx_copy_upto" = some eidxCopyUptoL)
  fns [hp ↦ ecuW list]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, ld64_rdW_specT, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE,
    evalE_idxAE, evalE_idxGE, evalE_tagE]

/-- **The `eidx_copy_upto` loop**: slot `j` of the source slice `(o, c)` (below the copy) pushed at
`so + j`, by induction on the count left. -/
theorem ecu_ok (m₀ : Mem) (o c so : Word) (xs : Array EIdx) (hx : SpineR m₀ o c xs)
    (hsrc : o.toNat + c.toNat ≤ so.toNat) :
    ∀ (K k : Nat) (m : Mem) (j : Word) (m' : Mem), c.toNat - j.toNat = K → j.toNat ≤ c.toNat →
      spTop m = so + j → (∀ i : Word, i < so → spW m i = spW m₀ i) →
      so.toNat + c.toNat ≤ (m.arr64 SPN).size → (m.arr64 SPN).size < 2 ^ 63 →
      (j < c → (136 : Word).toNat < (m.arr64 CTL).size) → ecuW.loop1 k m o c so j = some m' →
      MemFrame [SPN] [136] m m' ∧ StackGrew m m' ∧ spTop m' = so + c ∧
        SpineR m' (so + j) (c - j) (xs.toList.drop j.toNat).toArray := by
  intro K
  induction K with
  | zero =>
    intro k m j m' hK hj htop hbelow hso hspn h136 hL
    have hn : ¬ j < c := fun h => by have : j.toNat < c.toNat := h; omega
    have hjc : j = c := UInt64.toNat_inj.mp (by omega)
    cases k with
    | zero => simp [ecuW.loop1] at hL
    | succ k =>
    rw [ecuW.loop1.arm2 k m o c so j hn] at hL
    cases hL
    subst hjc
    have hdrop : xs.toList.drop j.toNat = [] := by
      apply List.drop_eq_nil_of_le; simp [hx.size]
    rw [hdrop, UInt64.sub_self]
    refine ⟨MemFrame.refl _ _ _, (StackKept.refl _).toGrew, htop, SpineR.nil_at m _ ?_⟩
    rw [UInt64.toNat_add]; simp; omega
  | succ K ih =>
    intro k m j m' hK hj htop hbelow hso hspn h136 hL
    have hlt : j < c := by
      have : j.toNat < c.toNat := by omega
      exact this
    have hlt' : j.toNat < c.toNat := hlt
    cases k with
    | zero => simp [ecuW.loop1] at hL
    | succ k =>
    rw [ecuW.loop1.arm1 k m o c so j hlt] at hL
    have hsoj : (so + j).toNat = so.toNat + j.toNat := by
      rw [UInt64.toNat_add]; simp; omega
    have hoj : (o + j).toNat = o.toNat + j.toNat := by
      have := hx.bound; rw [UInt64.toNat_add]; simp; omega
    have hsrcj : o + j < so := by rw [UInt64.lt_iff_toNat_lt, hoj]; omega
    have hw : rdW (m.arr64 SPN) (o + j) = spW m₀ (o + j) := hbelow _ hsrcj
    have hw32 : HW (spW m₀ (o + j)) := by
      have := hx.lt j.toNat hlt'; unfold HW; rw [L.toUInt64_toNat] at this; exact this
    rw [hw] at hL
    obtain ⟨hfr, hsp3, hgrew, hslot, hsz3⟩ := push_step m (so + j) (spW m₀ (o + j)) (by omega) (h136 hlt) htop
      (by omega)
    have hj1 : (j + 1).toNat = j.toNat + 1 := uint64_succ_toNat c j hlt
    have h1363 : (136 : Word).toNat < (((m.set64 SPN (so + j) (spW m₀ (o + j))).set64 CTL 136
        (so + j + 1)).arr64 CTL).size := by simp [L.Mem.size64_set64]; exact h136 hlt
    have hbelow3 : ∀ i : Word, i < so →
        spW ((m.set64 SPN (so + j) (spW m₀ (o + j))).set64 CTL 136 (so + j + 1)) i = spW m₀ i := by
      intro i hi
      have hi' : i < spTop m := by
        rw [htop, UInt64.lt_iff_toNat_lt, hsoj]; have := UInt64.lt_iff_toNat_lt.mp hi; omega
      rw [hgrew.below i hi']; exact hbelow i hi
    obtain ⟨hfr4, hgr4, htop4, hys⟩ := ih k _ (j + 1) m' (by omega) (by omega)
      (by rw [hsp3, UInt64.add_assoc]) hbelow3
      (by rw [hsz3]; exact hso) (by rw [hsz3]; exact hspn) (fun _ => h1363) hL
    refine ⟨hfr.trans hfr4, hgrew.trans hgr4, htop4, ?_⟩
    have hdrop : xs.toList.drop j.toNat = decE (spW m₀ (o + j)) :: xs.toList.drop (j.toNat + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [hx.size]; exact hlt')]
      congr 1
      have := hx.get j.toNat (by rw [hx.size]; exact hlt')
      simp only [Array.getElem_toList]; rw [this, L.toUInt64_toNat]
    have e1 : c - j = (c - (j + 1)) + 1 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, UInt64.toNat_sub_of_le _ _ (by simp [UInt64.le_iff_toNat_le]; omega),
        UInt64.toNat_sub_of_le _ _ (by simp [UInt64.le_iff_toNat_le]; omega), hj1]
      simp; omega
    have e2 : so + (j + 1) = so + j + 1 := by rw [UInt64.add_assoc]
    have hsjp1 : (so + j + 1).toNat = (so + j).toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    rw [e1, hdrop]
    rw [e2, hj1] at hys
    have hsize' : (m'.arr64 SPN).size = (m.arr64 SPN).size := by
      rw [hgr4.size, hsz3]
    refine SpineR.cons_slot m' (so + j) (c - (j + 1)) _ _ hw32 ?_ hys ?_ (by rw [hsize']; exact hspn)
    · have := hgr4.below (so + j) (by rw [hsp3, UInt64.lt_iff_toNat_lt, hsjp1]; omega)
      rw [this, hslot]
    · rw [hsize', UInt64.toNat_sub_of_le _ _ (by simp [UInt64.le_iff_toNat_le]; omega), hsoj]
      omega

/-- **`eidx_copy_upto` as a run**: the source slice (below the top) copied at the old top, the top
raised past it, only the stack and its top written. -/
theorem callW_eidxCopy (p : Prog) (hp : p.lookup "eidx_copy_upto" = some eidxCopyUptoL) (n : Nat) (m : Mem)
    (o c : Word) (xs : Array EIdx) (hx : SpineR m o c xs) (hsrc : o.toNat + c.toNat ≤ (spTop m).toNat)
    (hspn : (m.arr64 SPN).size < 2 ^ 63) (r : List Word) (m' : Mem)
    (h : callW p n "eidx_copy_upto" [o, c] m = some (r, m')) :
    MemFrame [SPN] [136] m m' ∧ StackGrew m m' ∧ r.headD 0 = spTop m ∧ spTop m' = spTop m + c ∧
      SpineR m' (spTop m) c xs := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨t, ht, -, hW⟩ := triple_of_callW (eidxCopy_spec p hp (n + 1) ⟨m, Locals.init []⟩ o c) h
  rw [ht] at hW
  simp only [ecuW] at hW
  obtain ⟨hg1, hW⟩ := of_ite_none hW
  obtain ⟨hg2, hW⟩ := of_ite_none hW
  cases hm : ecuW.loop1 (n + 1) m o c (rdW (m.arr64 CTL) 136) 0 with
  | none => rw [hm] at hW; simp [ecuW.k_loop1] at hW
  | some m₁ =>
  rw [hm] at hW
  simp only [ecuW.k_loop1, Option.some.injEq, Prod.mk.injEq] at hW
  obtain ⟨hr, rfl⟩ := hW
  have h64 : (m.arr64 SPN).size < 2 ^ 64 := by omega
  have hsolt : (rdW (m.arr64 CTL) 136).toNat ≤ (m.arr64 SPN).size := by
    have : ¬ (m.arr64 SPN).size < (rdW (m.arr64 CTL) 136).toNat := by
      intro h
      apply hg1
      simp only [L.Mem.len64] at *
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' h64]; exact h
    omega
  have hso : (rdW (m.arr64 CTL) 136).toNat + c.toNat ≤ (m.arr64 SPN).size := by
    have h2 := hg2
    simp only [L.Mem.len64] at h2
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat_of_lt' h64]; exact hsolt),
      UInt64.toNat_ofNat_of_lt' h64] at h2
    omega
  have h136 : (0 : Word) < c → (136 : Word).toNat < (m.arr64 CTL).size := by
    intro hc
    refine Classical.byContradiction fun h => ?_
    have h0 : spTop m = 0 := by
      simp only [spTop, rdW, Array.getElem?_eq_none (Nat.le_of_not_lt h)]; rfl
    rw [h0] at hsrc
    have := UInt64.lt_iff_toNat_lt.mp hc; simp at this hsrc; omega
  have hspt : spTop m = rdW (m.arr64 CTL) 136 + 0 := by rw [UInt64.add_zero]; rfl
  obtain ⟨hfr, hgr, htop, hys⟩ := ecu_ok m o c (rdW (m.arr64 CTL) 136) xs hx hsrc
    (c.toNat - (0 : Word).toNat) (n + 1) m 0 m₁ rfl (by simp) hspt (fun _ _ => rfl) hso hspn h136 hm
  refine ⟨hfr, hgr, by rw [← hr]; rfl, htop, ?_⟩
  simp at hys; exact hys

/-- `eidxCopyUpto` appends the range `xs[i:min k size]`. -/
theorem eidxCopyUpto_eq (xs : Array EIdx) (k : Nat) :
    ∀ (K i : Nat) (out : Array EIdx), min k xs.size - i = K →
      eidxCopyUpto xs k i out = out ++ xs.extract i (min k xs.size) := by
  intro K
  induction K with
  | zero =>
    intro i out hK
    rw [eidxCopyUpto]
    have : ¬ (i < k ∧ i < xs.size) := by omega
    simp only [this, dite_false]
    apply Array.ext' ; simp; omega
  | succ K ih =>
    intro i out hK
    rw [eidxCopyUpto]
    have h1 : i < k ∧ i < xs.size := by omega
    simp only [h1, and_self, dite_true]
    rw [ih (i + 1) _ (by omega)]
    apply Array.ext'
    simp only [Array.toList_append, Array.toList_push, Array.toList_extract, List.extract,
      List.append_assoc, List.singleton_append]
    congr 1
    have hl : i < xs.toList.length := by simpa using h1.2
    rw [List.drop_eq_getElem_cons hl, show min k xs.size - i = (min k xs.size - (i + 1)) + 1 by omega,
      List.take_succ_cons]
    simp

/-- **The values of an ι reduct**: the recursor's leading `p` arguments, then the fields from `q`. -/
theorem iotaVals_eq (args : Array EIdx) (p : Nat) (margs : Array EIdx) (q : Nat) :
    iotaVals args p margs q = args.extract 0 (min p args.size) ++ margs.extract q margs.size := by
  unfold iotaVals
  rw [eidxCopyUpto_eq args p _ 0 #[] rfl, eidxCopyUpto_eq margs margs.size _ q _ rfl]
  simp

/-- **The values of a folded ι reduct**: the prefix node, then `iotaVals`'. -/
theorem iotaValsAt_eq (pn : EIdx) (args : Array EIdx) (p : Nat) (margs : Array EIdx) (q : Nat) :
    iotaValsAt pn args p margs q =
      #[pn] ++ args.extract 0 (min p args.size) ++ margs.extract q margs.size := by
  unfold iotaValsAt
  rw [eidxCopyUpto_eq args p _ 0 #[pn] rfl, eidxCopyUpto_eq margs margs.size _ q _ rfl]
  simp

/-- A tail of a slice. -/
theorem SpineR.dropW {m : Mem} {off cnt : Word} {xs : Array EIdx} (h : SpineR m off cnt xs) (c : Word)
    (hc : c ≤ cnt) (hspn : (m.arr64 SPN).size < 2 ^ 63) : SpineR m (off + c) (cnt - c) (xs.extract c.toNat xs.size) := by
  have hb := h.bound
  have hsz := h.size
  have hc' : c.toNat ≤ cnt.toNat := hc
  have h1 : (cnt - c).toNat = cnt.toNat - c.toNat := UInt64.toNat_sub_of_le _ _ hc
  have h2 : (off + c).toNat = off.toNat + c.toNat := by
    rw [UInt64.toNat_add]; simp; omega
  refine ⟨by simp; omega, by omega, fun i hi => ?_, fun i hi => ?_⟩
  · have := h.lt (c.toNat + i) (by omega)
    have e : off + c + i.toUInt64 = off + (c.toNat + i).toUInt64 := by
      apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add]; omega
    rw [e]; exact this
  · have hi' : c.toNat + i < xs.size := by simp at hi; omega
    rw [Array.getElem_extract, h.get _ hi']
    congr 2
    apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add]; omega

/-- **One word pushed at the stack top** (`SPN[t] := v`, the top raised to `t + 1`; the top `t`
in bounds and `CTL` word 136 present). -/
theorem push1_ok (m : Mem) (v : Word) (hv : v.toNat < 2 ^ 32)
    (hlen : ¬ m.len64 SPN ≤ spTop m) (hspn : (m.arr64 SPN).size < 2 ^ 63)
    (h136 : (136 : Word).toNat < (m.arr64 CTL).size) :
    MemFrame [SPN] [136] m ((m.set64 SPN (spTop m) v).set64 CTL 136 (spTop m + 1)) ∧
      StackGrew m ((m.set64 SPN (spTop m) v).set64 CTL 136 (spTop m + 1)) ∧
      spTop ((m.set64 SPN (spTop m) v).set64 CTL 136 (spTop m + 1)) = spTop m + 1 ∧
      SpineR ((m.set64 SPN (spTop m) v).set64 CTL 136 (spTop m + 1)) (spTop m) 1 #[decE v] := by
  have hbd : (spTop m).toNat < (m.arr64 SPN).size := by
    have h : ¬ UInt64.ofNat (m.arr64 SPN).size ≤ spTop m := hlen
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at h
    omega
  have hfr := spnCtl_frame m (spTop m) v (spTop m + 1)
  have htop : spTop ((m.set64 SPN (spTop m) v).set64 CTL 136 (spTop m + 1)) = spTop m + 1 := by
    unfold spTop
    rw [rdW_set64, ite_eq_left ⟨rfl, rfl, by rw [L.Mem.size64_set64]; exact h136⟩]
  have hlt1 : (spTop m + 1).toNat = (spTop m).toNat + 1 := by
    rw [UInt64.toNat_add]; have : (1 : Word).toNat = 1 := rfl; omega
  have h0 : SpineR m (spTop m) 0 #[] :=
    ⟨rfl, by simp; omega, fun i hi => by simp at hi, fun i hi => by simp at hi⟩
  have hp := (h0.push hspn (by simpa using hbd) v hv).setCtl 136 (spTop m + 1)
  simp only [UInt64.add_zero, UInt64.zero_add, List.push_toArray, List.nil_append] at hp
  refine ⟨hfr, StackGrew.of_spnFrame hfr ?_ ?_, htop, hp⟩
  · rw [htop, UInt64.le_iff_toNat_le, hlt1]; omega
  · intro i hi
    rw [spW_setCtl, spW_set64_ne _ _ _ _ (fun h => by rw [h] at hi; exact absurd hi (UInt64.lt_irrefl _))]

/-- **`iota_rec_fire2`'s model, both outcomes** (generated; `iota_rec_fam` through its run,
`rule_body_at`, `mk_app_n`, `mk_app_n_from` lifted). -/
l_model fire2E_spec (p : Prog) (hp : p.lookup "iota_rec_fire2" = some iotaRecFire2L)
  fns [hp ↦ fire2E list]
  specs [callW_spec p n "drop_args", callW_spec p n "loose_bvars_bounded_fast", callW_spec p n "rule_body_at",
    callW_spec p n "lam_body", callW_spec p n "inst_lp", callW_spec p n "eidx_copy_upto",
    callW_spec p n "inst_list"]
  grind [arena_grind] fold [rpLen, ixLen] extra [ld64_rdW_specE, ld64_rdW_specT] unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]


theorem decOptR_some_rec (r : List Word) (h1 : r.headD 0 = 1) : decOptR r = some (decE (r.tail.headD 0)) := by
  unfold decOptR decOpt; rw [ite_eq_right (by rw [h1]; decide)]

theorem cpl_mkAppN (f : EIdx) (l : List EIdx) (a a' : AState) (x : EIdx)
    (h : (mkAppN f l).run a = .ok (x, a')) : cpl a' = cpl a := by
  have := keeps_cpl_mkAppNFrom f l.toArray 0
  rw [mkAppNFrom_eq_mkAppN] at this
  unfold Keeps at this
  exact this a x a' (by simpa using h)

/-- **`iota_rec_fire2` refines the fire past the major's arguments, both outcomes**: the errors are
`iota_rec_fam`'s. -/
theorem fire2_ref (p : Prog) (hp : IotaRecProg' p) (hc : IotaCallees p)
    (hw : WhnfCallees p) (hEI : ErecKeptInst p) (hER : ErecKeptRec p) (hEK : ErecKeptKnot p)
    (n : Nat) (hk : KnotUpTo p n) (F : Nat) (hnF : n ≤ F) (hn62 : n ≤ 2 ^ 62)
    (s₀ : St) (a₀ : AState) (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv)
    (MM : ModeMaps) (eb mode d c us recP so usj ctorP rl mo mn sn e ne : Word) (lps : List NIdx)
    (rule : IRecRule) (cvj : IConstantVal) (np nf : Nat) (args margs : Array EIdx)
    (hS : CoreS dn s₀.mem a₀ vis fe MM eb) (hm4 : mode < 4) (hebm : eb = (mode >>> 1) &&& 1)
    (hcw : HW c) (hus : HW us) (husj : HW usj) (he : HW e)
    (hlps : hslice? (erecP s₀.mem) (erRd s₀.mem (recP + (CI.cv + CV.lpsOff))).toNat
      (erRd s₀.mem (recP + (CI.cv + CV.lpsLen))).toNat = some lps)
    (hrule : decRule (erecP s₀.mem) rl.toNat = some rule)
    {fam : NIdx} (hci : decCI (erecP s₀.mem) ctorP.toNat = some (.ctorInfo cvj np nf fam))
    (hfe : FireEnv fe lps rule cvj)
    (hsa : SpineR s₀.mem so sn args) (hsat : so.toNat + sn.toNat ≤ (spTop s₀.mem).toNat)
    (hmI : (erRd s₀.mem (recP + CI.recMajor)).toNat + 1 = sn.toNat)
    (hsm : SpineR s₀.mem mo mn margs) (hsmt : mo + mn = spTop s₀.mem) :
    RefE (FamG p n) (fire2E p (n + 1) s₀.mem mode vis d c us recP so usj ctorP rl mo mn e ne)
      (iotaRecFire2T (decMode mode) (coreKnot (decMode mode) (decEager mode) fe id F) fe d.toNat (decI c) (erRd s₀.mem (recP + CI.recIsK) != 0) fam
        (erRd s₀.mem (recP + CI.recMajor)).toNat (erRd s₀.mem (recP + CI.recPrefix)).toNat np lps
        (decI us) args.toList (decI usj) cvj rule margs.toList (decE e) ne.toNat) a₀
      (CorePost decOptR dn s₀.mem vis fe MM eb ResW) := by
  simp only [fire2E]
  have hspn := hS.spn
  obtain ⟨hctw, hctor, hnfw, -, -, -, hrhsw, hrhs⟩ := decRule_rd (erRdOK s₀.mem) hrule
  have hk4 : erRd s₀.mem ctorP = 4 := Classical.byContradiction fun h =>
    (decCI_ctorR (erRdOK s₀.mem) hci).2 h _ _ _ _ rfl
  have hcpw : np = (erRd s₀.mem (ctorP + CI.ctorNparams)).toNat := by
    obtain ⟨cv', he, -⟩ := (decCI_ctorR (erRdOK s₀.mem) hci).1 hk4
    cases he; rfl
  have hmsz : (mo + mn).toNat = mo.toNat + mn.toNat := by
    have := hsm.bound; rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have hmsize : margs.toList.length = mn.toNat := by simp [hsm.size]
  -- the count
  have hlen_iff : margs.toList.length = np + rule.nfields ↔
      ¬ mn < erRd s₀.mem (ctorP + CI.ctorNparams) ∧ mn - erRd s₀.mem (ctorP + CI.ctorNparams) = erRd s₀.mem (rl + Rule.nfields) := by
    rw [hmsize, hcpw, hnfw]
    constructor
    · intro h
      refine ⟨fun h' => by have := UInt64.lt_iff_toNat_lt.mp h'; omega, ?_⟩
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)]; omega
    · rintro ⟨h1, h2⟩
      have h1' : (erRd s₀.mem (ctorP + CI.ctorNparams)).toNat ≤ mn.toNat := by
        have := UInt64.not_lt.mp h1; exact UInt64.le_iff_toNat_le.mp this
      have := congrArg UInt64.toNat h2
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1')] at this; omega
  have hres0 : RefE (FamG p n) (.ok ([0, 0], s₀.mem) : Except Err (List Word × Mem))
      (iotaRecFire2T (decMode mode) (coreKnot (decMode mode) (decEager mode) fe id F) fe d.toNat (decI c)
        (erRd s₀.mem (recP + CI.recIsK) != 0) fam (erRd s₀.mem (recP + CI.recMajor)).toNat (erRd s₀.mem (recP + CI.recPrefix)).toNat np lps (decI us) args.toList (decI usj) cvj
        rule margs.toList (decE e) ne.toNat) a₀ (CorePost decOptR dn s₀.mem vis fe MM eb ResW) ∨
      margs.toList.length = np + rule.nfields := by
    by_cases h : margs.toList.length = np + rule.nfields
    · exact .inr h
    · refine .inl (RefE.ret (by rw [iotaRecFire2T, ite_eq_right h]; rfl) ⟨⟨MM, hS, KeptAll.refl _ _,
        StackKept.refl _⟩, (L.Arena.decOptR_none rfl).symm, by show ResW [0, 0]; unfold ResW HW; decide⟩)
  by_cases l1 : mn < erRd s₀.mem (ctorP + CI.ctorNparams)
  · erw [ite_eq_left l1]
    exact hres0.resolve_right fun h => (hlen_iff.mp h).1 l1
  erw [ite_eq_right l1]
  by_cases l2 : mn - erRd s₀.mem (ctorP + CI.ctorNparams) ≠ erRd s₀.mem (rl + Rule.nfields)
  · erw [ite_eq_left l2]
    exact hres0.resolve_right fun h => l2 (hlen_iff.mp h).2
  erw [ite_eq_right l2]
  have hlen : margs.toList.length = np + rule.nfields :=
    hlen_iff.mpr ⟨l1, Classical.not_not.mp l2⟩
  have hcpm : np ≤ mn.toNat := by omega
  unfold iotaRecFire2T
  rw [ite_eq_left hlen]
  cases n with
  | zero => exact RefE.callE_zero (fun _ => rfl)
  | succ N =>
  -- the family
  have hfR := fam_ref p hp hc hw hEI hER hEK N (hk.mono (by omega)) F (by omega) (by omega)
    ⟨s₀.mem, Locals.init []⟩ a₀ dn vis fe MM eb mode d us recP so usj ctorP rl mo mn sn lps rule cvj
    np nf args margs hS hm4 hebm hus husj
  refine RefE.bindRun (s₀ := ⟨s₀.mem, Locals.init []⟩) (fun _ => rfl)
    (irFamE_spec p hp.fam (N + 1) ⟨s₀.mem, Locals.init []⟩ mode vis d us recP so usj ctorP rl mo mn)
    (fun hG => hG.nv) (fun hG => hG.mono (by omega)) (hfR hlps hrule hci hfe hsa hsat hmI hsm hsmt hcpm)
    fun rf s1 _ a1 c1 _ _ ⟨⟨M1, hS1, hK1, hSt1⟩, hr1, _⟩ => ?_
  have k1 := hER.all (by simp [iotaKeptFns]) (callW_of_callE c1)
  dsimp only [fire2E.k_iota_rec_fam]
  subst hr1
  refine RefE.retIf L.Arena.decBool_false_of (fun h => by simpa [decBool] using h)
    (fun _ => ⟨⟨M1, hS1, hK1, hSt1⟩, (L.Arena.decOptR_none rfl).symm, by show ResW [0, 0]; unfold ResW HW; decide⟩)
    fun g0 _ => ?_
  simp only [erRd_congr k1.1 k1.2.1]
  unfold iotaRecReductT
  replace hSt1 : StackKept s₀.mem s1.mem := hSt1
  have hspn1 : (s1.mem.arr64 SPN).size < 2 ^ 63 := by rw [hSt1.size]; exact hspn
  -- the prefix node
  refine RefE.bindLift (fun _ => rfl) fun rd md cd => ?_
  obtain ⟨hmd, hrund, hwd⟩ := callW_dropArgs p hp.toIotaProg' (N + 1) s1.mem a1 hS1.arena.base _ e he rd md cd
  subst hmd
  rw [ixLen_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := ne.toNat_lt; omega)] at hrund
  refine ⟨_, _, hrund, ?_⟩
  dsimp only [fire2E.k_drop_args]
  -- the closedness test
  refine RefE.bindLift (fun _ => rfl) fun rb mb cb => ?_
  obtain ⟨okb, ⟨Mb, hSb, hKb, hStb⟩, resb, -⟩ := CoreSpec.of_callW
    (hc.looseBVarsBoundedFast (N + 1) ⟨s1.mem, Locals.init []⟩ a1 dn vis fe M1 eb 0 (rd.headD 0) hS1 hwd) cb
  have hrunb := AM.run_of_ok _ _ okb
  rw [resb] at hrunb
  refine ⟨_, _, hrunb, ?_⟩
  dsimp only [fire2E.k_loose_bvars_bounded_fast]
  have kb := erecKeep_trans (hER.all (by simp [iotaKeptFns]) cb) k1
  simp only [erRd_congr kb.1 kb.2.1]
  have hSt1b := hSt1.trans hStb
  have hspnb : (mb.arr64 SPN).size < 2 ^ 63 := by rw [hSt1b.size]; exact hspn
  have hsab : SpineR mb so sn args := hsa.keep hSt1b.size hSt1b.below hsat hspn
  have hsatb : so.toNat + sn.toNat ≤ (spTop mb).toNat := by rw [hSt1b.1]; exact hsat
  have hsmb : SpineR mb mo mn margs :=
    hsm.keep hSt1b.size hSt1b.below (by rw [← hsmt]; have := hsm.bound; omega) hspn
  have hcp : erRd s₀.mem (ctorP + CI.ctorNparams) ≤ mn := UInt64.not_lt.mp l1
  have hrpl := rpLen_toNat (erRd s₀.mem (recP + CI.recMajor)) (erRd s₀.mem (recP + CI.recPrefix))
  have hp_eq : (if (erRd s₀.mem (recP + CI.recPrefix)).toNat < args.toList.length then
        (erRd s₀.mem (recP + CI.recPrefix)).toNat else args.toList.length) =
      (rpLen (erRd s₀.mem (recP + CI.recMajor)) (erRd s₀.mem (recP + CI.recPrefix))).toNat := by
    have hsz := hsa.size
    rw [hrpl]; simp only [Array.length_toList]; split <;> omega
  have hq_eq : (if np < margs.toList.length then np else margs.toList.length) =
      (erRd s₀.mem (ctorP + CI.ctorNparams)).toNat := by
    rw [← hcpw]; split <;> simp_all; omega
  have hrhs' : (decE (erRd s₀.mem (rl + Rule.rhs)) : EIdx) = rule.rhs := hrhs.symm
  have hst0 : 1 ≤ (spTop s₀.mem).toNat := by have := hsa.size; omega
  have htopS : (spTop s₀.mem).toNat = mo.toNat + mn.toNat := by
    have := congrArg UInt64.toNat hsmt; have := hsm.bound; have := hS.spn
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)] at *; omega
  refine RefE.split (fun h => by simpa [decBool] using h) (fun h => by simpa [decBool] using h)
    (fun hb _ => ?_) (fun hb _ => ?_)
  · -- the folded body
    refine RefE.bindLift (fun _ => rfl) fun rr m2 c2 => ?_
    obtain ⟨ok2, ⟨M2, hS2, hK2, hSt2⟩, res2, hr2⟩ := CoreSpec.of_callW
      (ruleBodyAt_refines' p hp.toIotaProg' hw.instLP hc.foldPrefix (N + 1) ⟨mb, Locals.init []⟩ _ dn vis fe Mb
        eb c (erRd s₀.mem rl) (erRd s₀.mem (recP + (CI.cv + CV.lpsOff)))
        (erRd s₀.mem (recP + (CI.cv + CV.lpsLen))) (erRd s₀.mem (rl + Rule.rhs))
        (erRd s₀.mem (recP + CI.recPrefix)) (erRd s₀.mem (rl + Rule.nfields)) us lps hSb hcw hctw hrhsw
        hus (by rw [kb.2.2.2]; exact hlps)) c2
    rw [← hctor, hrhs', ← hnfw] at ok2 res2 hS2
    have hrun2 := AM.run_of_ok _ _ ok2
    rw [res2] at hrun2
    simp only [decH] at hrun2
    refine ⟨_, _, hrun2, ?_⟩
    dsimp only [fire2E.k_rule_body_at]
    have k2 := erecKeep_trans (hER.all (by simp [iotaKeptFns]) c2) kb
    simp only [erRd_congr k2.1 k2.2.1]
    have hSt12 := hSt1b.trans hSt2
    have hspn2 : (m2.arr64 SPN).size < 2 ^ 63 := by rw [hSt12.size]; exact hspn
    -- the prefix node pushed
    refine RefE.abort0 (by decide) fun hlen => ?_
    have h136 : (136 : Word).toNat < (m2.arr64 CTL).size := by
      refine Classical.byContradiction fun hc => ?_
      have h0 : spTop m2 = 0 := by
        unfold spTop rdW; rw [Array.getElem?_eq_none (by omega)]; rfl
      have := congrArg UInt64.toNat (hSt12.1.symm.trans h0)
      simp at this; omega
    obtain ⟨hfrP, hgP, htopP, hpn⟩ := push1_ok m2 (rd.headD 0) hwd hlen hspn2 h136
    rw [show rdW (m2.arr64 CTL) 136 = spTop m2 from rfl]
    generalize hmP : (m2.set64 SPN (spTop m2) (rd.headD 0)).set64 CTL 136 (spTop m2 + 1) = mP at hfrP hgP htopP hpn ⊢
    have hspP : (mP.arr64 SPN).size < 2 ^ 63 := by rw [hgP.size]; exact hspn2
    have hSP := hS2.frame_stk hfrP (by simp) (by simp)
    have hsa2 : SpineR mP so sn args :=
      (hsab.keep hSt2.size hSt2.below hsatb hspnb).keep hgP.size hgP.below
        (by rw [hSt12.1]; exact hsat) hspn2
    have hxa := SpineR.take hsa2 (rpLen (erRd s₀.mem (recP + CI.recMajor)) (erRd s₀.mem (recP + CI.recPrefix)))
      (by rw [hrpl]; omega)
    have hP1 : (spTop mP).toNat = (spTop m2).toNat + 1 := by
      rw [htopP, UInt64.toNat_add]
      have : (spTop m2).toNat < 2 ^ 63 := by rw [hSt12.1]; have := hsm.bound; have := hS.spn; omega
      simp; omega
    have e12 : (spTop m2).toNat = (spTop s₀.mem).toNat := congrArg UInt64.toNat hSt12.1
    refine RefE.onlySim (fun _ => rfl) (fun _ _ h => h) fun rx m3 c3 => ?_
    obtain ⟨hfr3, hg3, -, htop3, hy3⟩ := callW_eidxCopy p hp.copy (N + 1) mP so _ _ hxa
      (by rw [hrpl]; omega) hspP rx m3 c3
    dsimp only [fire2E.k_eidx_copy_upto]
    have hS3 := hSP.frame_stk hfr3 (by simp) (by simp)
    -- the fields
    have hsm3 : SpineR m3 mo mn margs :=
      ((hsmb.keep hSt2.size hSt2.below (by rw [hSt1b.1]; omega)
        hspnb).keep hgP.size hgP.below (by rw [hSt12.1, ← hsmt]; have := hsm.bound; omega) hspn2).keep
        hg3.size hg3.below (by rw [htopP, UInt64.toNat_add, hSt12.1, ← hsmt]; have := hsm.bound; simp; omega)
        hspP
    have hspn3 : (m3.arr64 SPN).size < 2 ^ 63 := by rw [hg3.size]; exact hspP
    have hdr := hsm3.dropW (erRd s₀.mem (ctorP + CI.ctorNparams)) hcp hspn3
    have hsrc4 : (mo + erRd s₀.mem (ctorP + CI.ctorNparams)).toNat +
        (mn - erRd s₀.mem (ctorP + CI.ctorNparams)).toNat ≤ (spTop m3).toNat := by
      have hb := hsm.bound
      have e1 := UInt64.le_iff_toNat_le.mp hg3.top
      have e2 := UInt64.le_iff_toNat_le.mp hgP.top
      rw [hSt12.1] at e2
      have hcp' := UInt64.le_iff_toNat_le.mp hcp
      have hmm : (mo + mn).toNat = mo.toNat + mn.toNat := by
        rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
      have hmc : (mo + erRd s₀.mem (ctorP + CI.ctorNparams)).toNat =
          mo.toNat + (erRd s₀.mem (ctorP + CI.ctorNparams)).toNat := by
        rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [hmc, UInt64.toNat_sub_of_le _ _ hcp]
      have := congrArg UInt64.toNat hsmt; rw [hmm] at this
      omega
    refine RefE.onlySim (fun _ => rfl) (fun _ _ h => h) fun ry m4 c4 => ?_
    obtain ⟨hfr4, hg4, -, htop4, hy4⟩ := callW_eidxCopy p hp.copy (N + 1) m3 _ _ _ hdr hsrc4 hspn3 ry m4 c4
    dsimp only [fire2E.k_eidx_copy_upto_2]
    have hS4 := hS3.frame_stk hfr4 (by simp) (by simp)
    have hspn4 : (m4.arr64 SPN).size < 2 ^ 63 := by rw [hg4.size]; exact hspn3
    -- the values: the prefix node, the leading arguments, the fields
    have hb3 := hy3.bound
    have hb4 := hy4.bound
    have h23 : (spTop m3).toNat = (spTop mP).toNat +
        (rpLen (erRd s₀.mem (recP + CI.recMajor)) (erRd s₀.mem (recP + CI.recPrefix))).toNat := by
      rw [htop3, UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    have h34 : (spTop m4).toNat = (spTop m3).toNat +
        (mn - erRd s₀.mem (ctorP + CI.ctorNparams)).toNat := by
      rw [htop4, UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    have hpn4 := (hpn.keep hg3.size hg3.below (by rw [hP1]; simp) hspP).keep hg4.size hg4.below
      (by simp; omega) hspn3
    have hy3' := hy3.keep hg4.size hg4.below (by omega) hspn3
    have happ1 := SpineR.append hpn4 (by rw [← htopP]; exact hy3') hspn4
    have happ := SpineR.append happ1 (by
      have : spTop m2 + (1 + rpLen (erRd s₀.mem (recP + CI.recMajor)) (erRd s₀.mem (recP + CI.recPrefix))) =
          spTop m3 := by rw [htop3, htopP, UInt64.add_assoc]
      rw [this]; exact hy4) hspn4
    have hcnt : (1 + rpLen (erRd s₀.mem (recP + CI.recMajor)) (erRd s₀.mem (recP + CI.recPrefix)) +
        (mn - erRd s₀.mem (ctorP + CI.ctorNparams))).toNat =
        1 + (rpLen (erRd s₀.mem (recP + CI.recMajor)) (erRd s₀.mem (recP + CI.recPrefix))).toNat +
          (mn - erRd s₀.mem (ctorP + CI.ctorNparams)).toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_add]; simp; omega
    have hvals : iotaValsAt (decE (rd.headD 0)) args.toList.toArray
        (if (erRd s₀.mem (recP + CI.recPrefix)).toNat < args.toList.length then
          (erRd s₀.mem (recP + CI.recPrefix)).toNat else args.toList.length)
        margs.toList.toArray (if np < margs.toList.length then np else margs.toList.length) =
        #[decE (rd.headD 0)] ++ (args.toList.take (rpLen (erRd s₀.mem (recP + CI.recMajor))
          (erRd s₀.mem (recP + CI.recPrefix))).toNat).toArray ++
        margs.extract (erRd s₀.mem (ctorP + CI.ctorNparams)).toNat margs.size := by
      rw [iotaValsAt_eq, hp_eq, hq_eq]
      simp only [Array.toArray_toList, Array.length_toList]
      congr 2
      apply Array.ext'
      simp only [Array.toList_extract, List.extract, Nat.sub_zero, List.drop_zero]
      congr 1
      rw [hrpl]; have := hsa.size; omega
    rw [hvals]
    refine RefE.bindLift (fun _ => rfl) fun rz m5 c5 => ?_
    obtain ⟨ok5, ⟨M5, hS5, hK5, hSt5⟩, res5, hr5⟩ := CoreSpec.of_callW
      (hw.instList (N + 1) ⟨m4, Locals.init []⟩ _ dn vis fe M2 eb (rr.headD 0) (spTop m2) _ 0 _ hS4 hr2 happ
        (by show _ ≤ (spTop m4).toNat; rw [hcnt]; omega)) c5
    have hrun5 := AM.run_of_ok _ _ ok5
    rw [res5] at hrun5
    refine ⟨_, _, hrun5, ?_⟩
    dsimp only [fire2E.k_inst_list]
    have hg25 : StackGrew m2 m5 := ((hgP.trans hg3).trans hg4).trans hSt5.toGrew
    refine RefE.ret rfl ⟨⟨M5, hS5.frame_stk (MemFrame.setCtl _ _ _) (by simp) (by simp),
      hK1.trans (hKb.trans (hK2.trans hK5)), hSt12.trans (StackKept.restoreG' hg25)⟩, ?_, ?_⟩
    · rw [decOptR_some_rec _ rfl]; rfl
    · show ResW [1, rz.headD 0]; unfold ResW HW; exact ⟨by simp, hr5⟩
  · -- the rule's own body
    refine RefE.abort0 (by decide) fun hnov => ?_
    have hnov' : ¬ erRd s₀.mem (recP + CI.recPrefix) + erRd s₀.mem (rl + Rule.nfields) <
        erRd s₀.mem (recP + CI.recPrefix) := hnov
    have hk : (erRd s₀.mem (recP + CI.recPrefix) + erRd s₀.mem (rl + Rule.nfields)).toNat =
        (erRd s₀.mem (recP + CI.recPrefix)).toNat + rule.nfields := by
      rw [hnfw]; exact L.toNat_add_of_not_lt hnov'
    refine RefE.bindLift (fun _ => rfl) fun rl2 ml cl => ?_
    obtain ⟨hml, hrunl, hwl⟩ := callW_lamBody p hp.toIotaProg' (N + 1) mb _ hSb.arena.base _ _ hrhsw rl2 ml cl
    subst ml
    rw [hk, hrhs'] at hrunl
    refine ⟨_, _, hrunl, ?_⟩
    dsimp only [fire2E.k_lam_body]
    simp only [erRd_congr kb.1 kb.2.1]
    refine RefE.bindLift (fun _ => rfl) fun ri m2 c2 => ?_
    obtain ⟨ok2, ⟨M2, hS2, hK2, hSt2⟩, res2, hr2⟩ := CoreSpec.of_callW
      (hw.instLP (N + 1) ⟨mb, Locals.init []⟩ _ dn vis fe Mb eb (erRd s₀.mem (recP + (CI.cv + CV.lpsOff)))
        (erRd s₀.mem (recP + (CI.cv + CV.lpsLen))) us (rl2.headD 0) lps hSb hwl hus
        (by rw [kb.2.2.2]; exact hlps)) c2
    have hrun2 := AM.run_of_ok _ _ ok2
    rw [res2] at hrun2
    simp only [decH] at hrun2
    refine ⟨_, _, hrun2, ?_⟩
    dsimp only [fire2E.k_inst_lp]
    have k2 := erecKeep_trans (hER.all (by simp [iotaKeptFns]) c2) kb
    simp only [erRd_congr k2.1 k2.2.1]
    have hSt12 := hSt1b.trans hSt2
    have hsa2 : SpineR m2 so sn args := hsab.keep hSt2.size hSt2.below hsatb hspnb
    have hspn2 : (m2.arr64 SPN).size < 2 ^ 63 := by rw [hSt12.size]; exact hspn
    have hxa := SpineR.take hsa2 (rpLen (erRd s₀.mem (recP + CI.recMajor)) (erRd s₀.mem (recP + CI.recPrefix)))
      (by rw [hrpl]; omega)
    have hsat2 : so.toNat + sn.toNat ≤ (spTop m2).toNat := by rw [hSt12.1]; exact hsat
    refine RefE.onlySim (fun _ => rfl) (fun _ _ h => h) fun rx m3 c3 => ?_
    obtain ⟨hfr3, hg3, -, htop3, hy3⟩ := callW_eidxCopy p hp.copy (N + 1) m2 so _ _ hxa
      (by rw [hrpl]; omega) hspn2 rx m3 c3
    dsimp only [fire2E.k_eidx_copy_upto_3]
    have hS3 := hS2.frame_stk hfr3 (by simp) (by simp)
    have hsm2 : SpineR m2 mo mn margs :=
      hsmb.keep hSt2.size hSt2.below (by rw [hSt1b.1]; omega) hspnb
    have hsm3 : SpineR m3 mo mn margs := hsm2.keep hg3.size hg3.below
      (by rw [hSt12.1, ← hsmt]; have := hsm.bound; omega) hspn2
    have hspn3 : (m3.arr64 SPN).size < 2 ^ 63 := by rw [hg3.size]; exact hspn2
    have hdr := hsm3.dropW (erRd s₀.mem (ctorP + CI.ctorNparams)) hcp hspn3
    have hsrc4 : (mo + erRd s₀.mem (ctorP + CI.ctorNparams)).toNat +
        (mn - erRd s₀.mem (ctorP + CI.ctorNparams)).toNat ≤ (spTop m3).toNat := by
      have hb := hsm.bound
      have e1 := UInt64.le_iff_toNat_le.mp hg3.top
      rw [hSt12.1] at e1
      have hcp' := UInt64.le_iff_toNat_le.mp hcp
      have hmm : (mo + mn).toNat = mo.toNat + mn.toNat := by
        rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
      have hmc : (mo + erRd s₀.mem (ctorP + CI.ctorNparams)).toNat =
          mo.toNat + (erRd s₀.mem (ctorP + CI.ctorNparams)).toNat := by
        rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
      rw [hmc, UInt64.toNat_sub_of_le _ _ hcp]
      have := congrArg UInt64.toNat hsmt; rw [hmm] at this
      omega
    refine RefE.onlySim (fun _ => rfl) (fun _ _ h => h) fun ry m4 c4 => ?_
    obtain ⟨hfr4, hg4, -, htop4, hy4⟩ := callW_eidxCopy p hp.copy (N + 1) m3 _ _ _ hdr hsrc4 hspn3 ry m4 c4
    dsimp only [fire2E.k_eidx_copy_upto_4]
    have hS4 := hS3.frame_stk hfr4 (by simp) (by simp)
    have hspn4 : (m4.arr64 SPN).size < 2 ^ 63 := by rw [hg4.size]; exact hspn3
    have hb3 := hy3.bound
    have h23 : (spTop m3).toNat = (spTop m2).toNat +
        (rpLen (erRd s₀.mem (recP + CI.recMajor)) (erRd s₀.mem (recP + CI.recPrefix))).toNat := by
      rw [htop3, UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    have hy3' := hy3.keep hg4.size hg4.below (by omega) hspn3
    have happ := SpineR.append hy3' (by rw [← htop3]; exact hy4) hspn4
    have hb4 := hy4.bound
    have h34 : (spTop m4).toNat = (spTop m3).toNat +
        (mn - erRd s₀.mem (ctorP + CI.ctorNparams)).toNat := by
      rw [htop4, UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    have hcnt : (rpLen (erRd s₀.mem (recP + CI.recMajor)) (erRd s₀.mem (recP + CI.recPrefix)) +
        (mn - erRd s₀.mem (ctorP + CI.ctorNparams))).toNat =
        (rpLen (erRd s₀.mem (recP + CI.recMajor)) (erRd s₀.mem (recP + CI.recPrefix))).toNat +
          (mn - erRd s₀.mem (ctorP + CI.ctorNparams)).toNat := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    have hvals : iotaVals args.toList.toArray
        (if (erRd s₀.mem (recP + CI.recPrefix)).toNat < args.toList.length then
          (erRd s₀.mem (recP + CI.recPrefix)).toNat else args.toList.length)
        margs.toList.toArray (if np < margs.toList.length then np else margs.toList.length) =
        (args.toList.take (rpLen (erRd s₀.mem (recP + CI.recMajor))
          (erRd s₀.mem (recP + CI.recPrefix))).toNat).toArray ++
        margs.extract (erRd s₀.mem (ctorP + CI.ctorNparams)).toNat margs.size := by
      rw [iotaVals_eq, hp_eq, hq_eq]
      simp only [Array.toArray_toList, Array.length_toList]
      congr 1
      apply Array.ext'
      simp only [Array.toList_extract, List.extract, Nat.sub_zero, List.drop_zero]
      congr 1
      rw [hrpl]; have := hsa.size; omega
    rw [hvals]
    refine RefE.bindLift (fun _ => rfl) fun rz m5 c5 => ?_
    obtain ⟨ok5, ⟨M5, hS5, hK5, hSt5⟩, res5, hr5⟩ := CoreSpec.of_callW
      (hw.instList (N + 1) ⟨m4, Locals.init []⟩ _ dn vis fe M2 eb (ri.headD 0) (spTop m2) _ 0 _ hS4 hr2 happ
        (by show _ ≤ (spTop m4).toNat; rw [hcnt]; omega)) c5
    have hrun5 := AM.run_of_ok _ _ ok5
    rw [res5] at hrun5
    refine ⟨_, _, hrun5, ?_⟩
    dsimp only [fire2E.k_inst_list]
    have hg25 : StackGrew m2 m5 := (hg3.trans hg4).trans hSt5.toGrew
    refine RefE.ret rfl ⟨⟨M5, hS5.frame_stk (MemFrame.setCtl _ _ _) (by simp) (by simp),
      hK1.trans (hKb.trans (hK2.trans hK5)), hSt12.trans (StackKept.restoreG' hg25)⟩, ?_, ?_⟩
    · rw [decOptR_some_rec _ rfl]; rfl
    · show ResW [1, rz.headD 0]; unfold ResW HW; exact ⟨by simp, hr5⟩

/-- **`iota_rec_fire2` refines the fire past the major's arguments** (`fire2_ref`'s ok half). -/
theorem iotaRecFire2_refines' (p : Prog) (hp : IotaRecProg' p) (hc : IotaCallees p)
    (hw : WhnfCallees p) (hEI : ErecKeptInst p) (hER : ErecKeptRec p) (hEK : ErecKeptKnot p) :
    ∀ (n : Nat), KnotUpTo p n → ∀ (F : Nat), n ≤ F → n ≤ 2 ^ 62 →
    ∀ (s₀ : St) (a₀ : AState) (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv)
    (MM : ModeMaps) (eb mode d c us recP so usj ctorP rl mo mn sn e ne : Word) (lps : List NIdx)
    (rule : IRecRule) (cvj : IConstantVal) (np nf : Nat) (fam : NIdx) (args margs : Array EIdx),
    CoreS dn s₀.mem a₀ vis fe MM eb → mode < 4 → eb = (mode >>> 1) &&& 1 → HW c → HW us → HW usj → HW e →
    hslice? (erecP s₀.mem) (erRd s₀.mem (recP + (CI.cv + CV.lpsOff))).toNat
      (erRd s₀.mem (recP + (CI.cv + CV.lpsLen))).toNat = some lps →
    decRule (erecP s₀.mem) rl.toNat = some rule →
    decCI (erecP s₀.mem) ctorP.toNat = some (.ctorInfo cvj np nf fam) →
    FireEnv fe lps rule cvj →
    SpineR s₀.mem so sn args → so.toNat + sn.toNat ≤ (spTop s₀.mem).toNat →
    (erRd s₀.mem (recP + CI.recMajor)).toNat + 1 = sn.toNat →
    SpineR s₀.mem mo mn margs → mo + mn = spTop s₀.mem →
    CoreSpec p (n + 1) "iota_rec_fire2" [mode, vis, d, c, us, recP, so, usj, ctorP, rl, mo, mn, e, ne]
      (iotaRecFire2T (decMode mode) (coreKnot (decMode mode) (decEager mode) fe id F) fe d.toNat (decI c) (erRd s₀.mem (recP + CI.recIsK) != 0) fam
        (erRd s₀.mem (recP + CI.recMajor)).toNat (erRd s₀.mem (recP + CI.recPrefix)).toNat np lps
        (decI us) args.toList (decI usj) cvj rule margs.toList (decE e) ne.toNat) decOptR s₀ a₀ dn vis fe MM eb ResW :=
  fun n hk F hnF hn62 s₀ a₀ dn vis fe MM eb mode d c us recP so usj ctorP rl mo mn sn e ne lps rule cvj np nf _fam
      args margs hS hm4 hebm hcw hus husj he hlps hrule hci hfe hsa hsat hmI hsm hsmt =>
    RefE.coreSpec (fire2E_spec p hp.fire2 (n + 1) s₀ mode vis d c us recP so usj ctorP rl mo mn e ne)
      (fire2_ref p hp hc hw hEI hER hEK n hk F hnF hn62 s₀ a₀ dn vis fe MM eb mode d c us recP so usj
        ctorP rl mo mn sn e ne lps rule cvj np nf args margs hS hm4 hebm hcw hus husj he hlps hrule hci hfe
        hsa hsat hmI hsm hsmt)

/-! ## `iota_rec_fire(mode, vis, d, c, us, recP, so, usj, ctorP, rl, major)` -/

/-- **`iota_rec_fire` refines the fire, both outcomes** (the major's arguments, then
`iotaRecFire2T`, the top put back): the errors are `iota_rec_fire2`'s. -/
theorem fire_ref (p : Prog) (hp : IotaRecProg' p) (hc : IotaCallees p)
    (hw : WhnfCallees p) (hEI : ErecKeptInst p) (hER : ErecKeptRec p) (hEK : ErecKeptKnot p)
    (n : Nat) (hk : KnotUpTo p n) (F : Nat) (hnF : n ≤ F) (hn62 : n ≤ 2 ^ 62)
    (s₀ : St) (a₀ : AState) (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv)
    (MM : ModeMaps) (eb mode d c us recP so usj ctorP rl major sn e ne : Word) (lps : List NIdx)
    (rule : IRecRule) (cvj : IConstantVal) (np nf : Nat) (args : Array EIdx)
    (hS : CoreS dn s₀.mem a₀ vis fe MM eb) (hm4 : mode < 4) (hebm : eb = (mode >>> 1) &&& 1)
    (hcw : HW c) (hus : HW us) (husj : HW usj) (hmaj : HW major) (he : HW e)
    (hlps : hslice? (erecP s₀.mem) (erRd s₀.mem (recP + (CI.cv + CV.lpsOff))).toNat
      (erRd s₀.mem (recP + (CI.cv + CV.lpsLen))).toNat = some lps)
    (hrule : decRule (erecP s₀.mem) rl.toNat = some rule)
    {fam : NIdx} (hci : decCI (erecP s₀.mem) ctorP.toNat = some (.ctorInfo cvj np nf fam))
    (hfe : FireEnv fe lps rule cvj)
    (hsa : SpineR s₀.mem so sn args) (hsat : so.toNat + sn.toNat ≤ (spTop s₀.mem).toNat)
    (hmI : (erRd s₀.mem (recP + CI.recMajor)).toNat + 1 = sn.toNat) :
    RefE (FamG p n) (irFireE p (n + 1) s₀.mem mode vis d c us recP so usj ctorP rl major e ne)
      (iotaRecFireT (decMode mode) (coreKnot (decMode mode) (decEager mode) fe id F) fe d.toNat (decI c) (erRd s₀.mem (recP + CI.recIsK) != 0) fam
        (erRd s₀.mem (recP + CI.recMajor)).toNat (erRd s₀.mem (recP + CI.recPrefix)).toNat np lps
        (decI us) args.toList (decE major) (decI usj) cvj rule (decE e) ne.toNat) a₀
      (CorePost decOptR dn s₀.mem vis fe MM eb ResW) := by
  simp only [irFireE]
  have hspn := hS.spn
  cases n with
  | zero => rw [callW_zero, liftE_none, irFireE.k_get_app_args.none]; exact RefE.of_cls0 (by simp)
  | succ N =>
  -- the major's arguments
  unfold iotaRecFireT
  refine RefE.bindLift (fun _ => rfl) fun ra m1 c1 => ?_
  obtain ⟨t1, ht1, -, fr1, gr1, hr0, htop1, xs, hrunA, hxs⟩ := triple_of_callW
    (getAppArgs_refines' p hp.spine.args hp.spine.cnt hp.spine.fill (N + 1) ⟨s₀.mem, Locals.init []⟩ a₀
      hS.arena.base major hmaj hspn) c1
  rw [ht1] at fr1 gr1 htop1 hxs
  have hS1 : CoreS dn m1 a₀ vis fe MM eb := hS.frame_stk fr1 (by simp) (by simp)
  have k1 := hER.all (by simp [iotaKeptFns]) c1
  refine ⟨_, _, hrunA, ?_⟩
  simp only [irFireE.k_get_app_args]
  have hsa1 := hsa.keep gr1.size gr1.below hsat hspn
  have hsat1 : so.toNat + sn.toNat ≤ (spTop m1).toNat := by
    have := UInt64.le_iff_toNat_le.mp gr1.1
    have htq : (spTop ({ mem := s₀.mem, loc := Locals.init [] } : St).mem).toNat =
      (spTop s₀.mem).toNat := rfl
    omega
  have hsm1 : ra.headD 0 + ra.tail.headD 0 = spTop m1 := by rw [htop1, hr0]
  -- the fire
  have h := fire2_ref p hp hc hw hEI hER hEK N (hk.mono (by omega)) F (by omega) (by omega)
    ⟨m1, Locals.init []⟩ a₀ dn vis fe MM eb mode d c us recP so usj ctorP rl (ra.headD 0)
    (ra.tail.headD 0) sn e ne lps rule cvj np nf args xs.toArray hS1 hm4 hebm hcw hus husj he
  rw [k1.2.2.1, k1.2.2.2] at h
  rw [← bind_pure (iotaRecFire2T _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)]
  refine RefE.bindRun (s₀ := ⟨m1, Locals.init []⟩) (fun _ => rfl)
    (fire2E_spec p hp.fire2 (N + 1) ⟨m1, Locals.init []⟩ mode vis d c us recP so usj ctorP rl (ra.headD 0)
      (ra.tail.headD 0) e ne) (fun hG => hG.nv) (fun hG => hG.mono (by omega))
    (h hlps hrule hci hfe hsa1 hsat1 hmI hxs hsm1) fun rf s2 _ a2 _ _ _ hP => ?_
  obtain ⟨M2, hS2, hK2, hSt2⟩ := hP.after
  exact RefE.ret rfl ⟨⟨M2, hS2.frame_stk (MemFrame.setCtl _ _ _) (by simp) (by simp), hK2,
    StackKept.restoreG' (gr1.trans hSt2.toGrew)⟩, hP.res, hP.valid⟩

/-- **`iota_rec_fire` refines the fire** (`fire_ref`'s ok half). -/
theorem iotaRecFire_refines' (p : Prog) (hp : IotaRecProg' p) (hc : IotaCallees p)
    (hw : WhnfCallees p) (hEI : ErecKeptInst p) (hER : ErecKeptRec p) (hEK : ErecKeptKnot p) :
    ∀ (n : Nat), KnotUpTo p n → ∀ (F : Nat), n ≤ F → n ≤ 2 ^ 62 →
    ∀ (s₀ : St) (a₀ : AState) (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv)
    (MM : ModeMaps) (eb mode d c us recP so usj ctorP rl major sn e ne : Word) (lps : List NIdx)
    (rule : IRecRule) (cvj : IConstantVal) (np nf : Nat) (fam : NIdx) (args : Array EIdx),
    CoreS dn s₀.mem a₀ vis fe MM eb → mode < 4 → eb = (mode >>> 1) &&& 1 → HW c → HW us → HW usj →
    HW major → HW e →
    hslice? (erecP s₀.mem) (erRd s₀.mem (recP + (CI.cv + CV.lpsOff))).toNat
      (erRd s₀.mem (recP + (CI.cv + CV.lpsLen))).toNat = some lps →
    decRule (erecP s₀.mem) rl.toNat = some rule →
    decCI (erecP s₀.mem) ctorP.toNat = some (.ctorInfo cvj np nf fam) →
    FireEnv fe lps rule cvj →
    SpineR s₀.mem so sn args → so.toNat + sn.toNat ≤ (spTop s₀.mem).toNat →
    (erRd s₀.mem (recP + CI.recMajor)).toNat + 1 = sn.toNat →
    CoreSpec p (n + 1) "iota_rec_fire" [mode, vis, d, c, us, recP, so, usj, ctorP, rl, major, e, ne]
      (iotaRecFireT (decMode mode) (coreKnot (decMode mode) (decEager mode) fe id F) fe d.toNat (decI c) (erRd s₀.mem (recP + CI.recIsK) != 0) fam
        (erRd s₀.mem (recP + CI.recMajor)).toNat (erRd s₀.mem (recP + CI.recPrefix)).toNat np lps
        (decI us) args.toList (decE major) (decI usj) cvj rule (decE e) ne.toNat) decOptR s₀ a₀ dn vis fe MM eb
      ResW :=
  fun n hk F hnF hn62 s₀ a₀ dn vis fe MM eb mode d c us recP so usj ctorP rl major sn e ne lps rule cvj np
      nf _fam args hS hm4 hebm hcw hus husj hmaj he hlps hrule hci hfe hsa hsat hmI =>
    RefE.coreSpec (irFireE_spec p hp.fire (n + 1) s₀ mode vis d c us recP so usj ctorP rl major e ne)
      (fire_ref p hp hc hw hEI hER hEK n hk F hnF hn62 s₀ a₀ dn vis fe MM eb mode d c us recP so usj
        ctorP rl major sn e ne lps rule cvj np nf args hS hm4 hebm hcw hus husj hmaj he hlps hrule hci hfe hsa
        hsat hmI)

/-! ## `env_find` and `intern_bvar` as runs -/

/-- **`env_find` as a run**: the memory unchanged, `find?` decoded at the record pool. -/
theorem irEnvFind (p : Prog) (hp : IotaProg' p) (n : Nat) (_dn : NIdx → Option ConLeche.Name)
    (m : Mem) (vis : Word) (fe : IFEnv) (hE : EnvR m vis fe) (w : Word) (hw : HW w)
    (r : List Word) (m' : Mem) (h : callW p n "env_find" [w, vis] m = some (r, m')) :
    m' = m ∧ (r.headD 0 = 0 → fe.find? (decI w) = none) ∧
      (r.headD 0 ≠ 0 → ∃ ci, fe.find? (decI w) = some ci ∧
        decCI (erecP m) (r.tail.headD 0).toNat = some ci) := by
  obtain ⟨s', hs', h1, -, hfind, hdec⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (envFind_refines p hp.envrow hp.baserow hp.envfind n _ vis w hE hw) h
  refine ⟨hs'.symm.trans h1, fun h0 => by rw [hfind]; simp only [envFound, h0, ↓reduceIte], fun h0 => ?_⟩
  obtain ⟨ci, hci⟩ := hdec h0
  exact ⟨ci, by rw [hfind]; simp only [envFound, h0, ↓reduceIte]; exact hci, hci⟩

/-- **`intern_bvar` under `CoreS`.** -/
theorem irCallW_internBVar (p : Prog) (hp : IotaRecProg' p) (n : Nat)
    {dn : NIdx → Option ConLeche.Name} {m : Mem} {a : AState} {vis : Word} {fe : IFEnv}
    {M : ModeMaps} {eb : Word} (hS : CoreS dn m a vis fe M eb) (u : Word) (r : List Word) (m' : Mem)
    (h : callW p n "intern_bvar" [u] m = some (r, m')) :
    (internE (.bvar u.toNat)).run a = .ok (decE (r.headD 0), AM.st (internE (.bvar u.toNat)) a) ∧
    CoreS dn m' (AM.st (internE (.bvar u.toNat)) a) vis fe M eb ∧ StackKept m m' ∧
    m'.arr64 EREC = m.arr64 EREC ∧ (m'.arr64 SPN) = m.arr64 SPN := by
  obtain ⟨s', rfl, -, hm⟩ := triple_of_callW
    (internBVar_spec p hp.bvf hp.bvp hp.bvi n ⟨m, Locals.init []⟩ u) h
  obtain ⟨h1, h2, h3⟩ := internBVar_D m a hS.arena u _ _ hm
  have hfr := binternW_frame _ _ _ _ hm
  have hrun := AM.run_of_ok _ _ h1
  rw [h3] at hrun
  obtain ⟨-, hst, -⟩ := AM.of_run_ok _ _ _ _ hrun
  have hcpl : cpl (AM.st (internE (.bvar u.toNat)) a) = cpl a := by
    have := keeps_cpl_internBVar u.toNat
    unfold Keeps at this
    exact this a _ _ hrun
  refine ⟨hrun, hS.of_bvar h2 hcpl hfr, ?_, hfr.arr EREC (by simp [tier1, BREC, BSLOT, EREC]) (by decide),
    hfr.arr SPN (by simp [tier1, BREC, BSLOT, SPN]) (by decide)⟩
  have hspn : s'.mem.arr64 SPN = m.arr64 SPN := hfr.arr SPN (by simp [tier1, BREC, BSLOT, SPN]) (by decide)
  have h136 : rdW (s'.mem.arr64 CTL) 136 = rdW (m.arr64 CTL) 136 := hfr.ctl 136 (by simp)
  exact StackKept.of_frame hfr

/-! ## `iota_rec_major(mode, vis, d, c, us, recP, so, sn)` -/

theorem findRule_mem : ∀ (rules : List IRecRule) (c : NIdx) (rl : IRecRule),
    findRule rules c = some rl → rl ∈ rules ∧ rl.ctor = c
  | [], _, _, h => by simp [findRule] at h
  | x :: xs, c, rl, h => by
    simp only [findRule] at h
    split at h
    · rename_i hx; cases h; exact ⟨List.mem_cons_self .., by simpa using hx⟩
    · obtain ⟨h1, h2⟩ := findRule_mem xs c rl h; exact ⟨List.mem_cons_of_mem _ h1, h2⟩


/-- A found rule's record is one of the slice's: `find_rule` answers `ro + Rule.size * j`, `j < rc`. -/
theorem frN_found (rd : Word → Word) (ro rc c : Word) (i : Nat) (hne : (frN rd ro rc c i).headD 0 ≠ 0) :
    ∃ j : Word, j < rc ∧ (frN rd ro rc c i).tail.headD 0 = ro + Rule.size * j := by
  fun_induction frN rd ro rc c i with
  | case1 i hi _ => exact ⟨UInt64.ofNat i, UInt64.lt_iff_toNat_lt.mpr (by have := rc.toNat_lt; simp; omega), rfl⟩
  | case2 i _ _ ih => exact ih hne
  | case3 => simp at hne

/-- **`find_rule`'s answer decodes** when it found one. -/
theorem findRule_found (p : Prog) (hp : p.lookup "find_rule" = some findRuleL) (n : Nat) (m : Mem)
    (ro rc c : Word) (rules : List IRecRule)
    (hr : decRules (erecP m) ro.toNat rc.toNat = some rules) (r : List Word) (m' : Mem)
    (h : callW p n "find_rule" [ro, rc, c] m = some (r, m')) (hne : r.headD 0 ≠ 0) :
    ∃ rule, decRule (erecP m) (r.tail.headD 0).toNat = some rule := by
  obtain ⟨t, ht, -, -, hW⟩ := triple_of_callW (findRule_spec p hp n ⟨m, Locals.init []⟩ ro rc c) h
  subst hW
  obtain ⟨j, hj, hq⟩ := frN_found _ ro rc c 0 hne
  obtain ⟨hl, hg⟩ := decRules_get hr
  have hj' : j.toNat < rc.toNat := hj
  have hdr := hg j.toNat hj'
  obtain ⟨rule, hrule⟩ : ∃ rule, rules[j.toNat]? = some rule :=
    ⟨rules[j.toNat], List.getElem?_eq_getElem (by omega)⟩
  rw [hrule] at hdr
  have hw := rule_idx (erRdOK m) ro j hdr
  refine ⟨rule, ?_⟩
  rw [hq]
  show decRule (erecP m) (ro + Rule.size * j).toNat = some rule
  rw [hw]; exact hdr

/-- `prepare_major`'s error claim at fuel `N + 1` (the premises of `prepareMajor_refines'`). -/
def PrepareMajorE (p : Prog) : Prop :=
  ∀ (N : Nat), KnotUpTo p N → KnotUpToE p N → ∀ (F : Nat), N ≤ F → N ≤ 2 ^ 62 →
    ∀ (s₀ : St) (a₀ : AState) (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv)
    (MM : ModeMaps) (eb mode d rec isK ro rc major : Word) (rules : List IRecRule),
    CoreS dn s₀.mem a₀ vis fe MM eb → mode < 4 → eb = (mode >>> 1) &&& 1 → HW major →
    decRules (erecP s₀.mem) ro.toNat rc.toNat = some rules →
    CoreSpecE p (N + 1) "prepare_major" [mode, vis, d, rec, isK, ro, rc, major]
      (prepareMajor (decMode mode) (coreKnot (decMode mode) (decEager mode) fe id F) fe d.toNat (decI rec)
        (isK != 0) rules (decE major)) s₀ a₀

/-- `iota_rec_fire`'s error claim at fuel `N + 1` (the premises of `iotaRecFire_refines'`). -/
def IotaRecFireE (p : Prog) : Prop :=
  ∀ (N : Nat), KnotUpTo p N → KnotUpToE p N → ∀ (F : Nat), N ≤ F → N ≤ 2 ^ 62 →
    ∀ (s₀ : St) (a₀ : AState) (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv)
    (MM : ModeMaps) (eb mode d c us recP so usj ctorP rl major sn e ne : Word) (lps : List NIdx)
    (rule : IRecRule) (cvj : IConstantVal) (np nf : Nat) (fam : NIdx) (args : Array EIdx),
    CoreS dn s₀.mem a₀ vis fe MM eb → mode < 4 → eb = (mode >>> 1) &&& 1 → HW c → HW us → HW usj →
    HW major → HW e →
    hslice? (erecP s₀.mem) (erRd s₀.mem (recP + (CI.cv + CV.lpsOff))).toNat
      (erRd s₀.mem (recP + (CI.cv + CV.lpsLen))).toNat = some lps →
    decRule (erecP s₀.mem) rl.toNat = some rule →
    decCI (erecP s₀.mem) ctorP.toNat = some (.ctorInfo cvj np nf fam) →
    FireEnv fe lps rule cvj →
    SpineR s₀.mem so sn args → so.toNat + sn.toNat ≤ (spTop s₀.mem).toNat →
    (erRd s₀.mem (recP + CI.recMajor)).toNat + 1 = sn.toNat →
    CoreSpecE p (N + 1) "iota_rec_fire" [mode, vis, d, c, us, recP, so, usj, ctorP, rl, major, e, ne]
      (iotaRecFireT (decMode mode) (coreKnot (decMode mode) (decEager mode) fe id F) fe d.toNat (decI c)
        (erRd s₀.mem (recP + CI.recIsK) != 0) fam
        (erRd s₀.mem (recP + CI.recMajor)).toNat (erRd s₀.mem (recP + CI.recPrefix)).toNat np lps
        (decI us) args.toList (decE major) (decI usj) cvj rule (decE e) ne.toNat) s₀ a₀

/-! ## A constructor view is the environment's -/

theorem AM.run_bind_ok' {α β : Type} {x : AM α} {f : α → AM β} {a a' : AState} {v : β}
    (h : (x >>= f).run a = .ok (v, a')) : ∃ y a₁, x.run a = .ok (y, a₁) ∧ (f y).run a₁ = .ok (v, a') := by
  rw [StateT.run_bind] at h
  cases hx : x.run a with
  | error e => rw [hx] at h; cases h
  | ok q => rw [hx] at h; exact ⟨q.1, q.2, rfl, h⟩

theorem AM.run_pure_ok {α : Type} {x v : α} {a a' : AState} (h : (pure x : AM α).run a = .ok (v, a')) :
    v = x := by
  have := (Prod.mk.inj (Except.ok.inj h)).1; exact this.symm

/-- **A constructor view's record is the environment's**: `fe.find?` gives the view's record. -/
def ViewFound (fe : IFEnv) (v : MajorView) : Prop :=
  ∀ e cj usj cvj nP nF ind, v = .ctor e cj usj cvj nP nF ind →
    fe.find? cj = some (.ctorInfo cvj nP nF ind)

theorem ViewFound.stuck (fe : IFEnv) (e : EIdx) : ViewFound fe (.stuck e) :=
  fun _ _ _ _ _ _ _ h => by cases h

theorem ctorView_found {fe : IFEnv} {e : EIdx} {a a' : AState} {v : MajorView}
    (h : (ctorView fe e).run a = .ok (v, a')) : ViewFound fe v := by
  unfold ctorView at h
  obtain ⟨hd, a1, -, h⟩ := AM.run_bind_ok' h
  split at h
  · obtain ⟨o, a2, -, h⟩ := AM.run_bind_ok' h
    split at h
    · simp [failDanglingE, ConRon.Arena.fail, StateT.run] at h; cases h
    · rename_i cj usj
      split at h
      · rename_i cvj nP nF ind hf
        rw [AM.run_pure_ok h]
        intro _ _ _ _ _ _ _ hv
        cases hv; exact hf
      · rw [AM.run_pure_ok h]; exact ViewFound.stuck _ _
  · rw [AM.run_pure_ok h]; exact ViewFound.stuck _ _

theorem majorToCtor_found {mode : ConLeche.CheckMode} {r : CoreFnsA} {fe : IFEnv} {d : Nat} {rec : NIdx}
    {isK : Bool} {rules : List IRecRule} {major : EIdx} {a a' : AState} {v : MajorView}
    (h : (majorToCtor mode r fe d rec isK rules major).run a = .ok (v, a')) : ViewFound fe v := by
  unfold majorToCtor at h
  obtain ⟨v1, a1, h1, h⟩ := AM.run_bind_ok' h
  split at h
  · rw [AM.run_pure_ok h]; exact ctorView_found h1
  · obtain ⟨x, a2, -, h⟩ := AM.run_bind_ok' h
    split at h
    · rw [AM.run_pure_ok h]; exact ViewFound.stuck _ _
    · exact ctorView_found h

theorem prepareMajorWhnf_found {mode : ConLeche.CheckMode} {r : CoreFnsA} {fe : IFEnv} {d : Nat}
    {rec : NIdx} {isK : Bool} {rules : List IRecRule} {major : EIdx} {a a' : AState} {v : MajorView}
    (h : (prepareMajorWhnf mode r fe d rec isK rules major).run a = .ok (v, a')) : ViewFound fe v := by
  unfold prepareMajorWhnf at h
  obtain ⟨_, _, -, h⟩ := AM.run_bind_ok' h
  obtain ⟨_, _, -, h⟩ := AM.run_bind_ok' h
  exact majorToCtor_found h

theorem prepareMajorProof_found {mode : ConLeche.CheckMode} {r : CoreFnsA} {fe : IFEnv} {d : Nat}
    {rec : NIdx} {isK : Bool} {rules : List IRecRule} {vE : MajorView} {a a' : AState} {v : MajorView}
    (hf : ViewFound fe vE)
    (h : (prepareMajorProof mode r fe d rec isK rules vE).run a = .ok (v, a')) : ViewFound fe v := by
  unfold prepareMajorProof at h
  obtain ⟨_, _, -, h⟩ := AM.run_bind_ok' h
  split at h
  · rw [AM.run_pure_ok h]; exact hf
  · exact prepareMajorWhnf_found h

theorem prepareMajor_found {mode : ConLeche.CheckMode} {r : CoreFnsA} {fe : IFEnv} {d : Nat}
    {rec : NIdx} {isK : Bool} {rules : List IRecRule} {major : EIdx} {a a' : AState} {v : MajorView}
    (h : (prepareMajor mode r fe d rec isK rules major).run a = .ok (v, a')) : ViewFound fe v := by
  unfold prepareMajor at h
  split at h
  · exact majorToCtor_found h
  · have tail : ∀ (vE : MajorView) (a2 : AState), ViewFound fe vE →
        (if vE.isCtor = true then (do
            let b ← isNatSuccApp vE.expr
            if b = true then prepareMajorProof mode r fe d rec isK rules vE else pure vE)
          else prepareMajorProof mode r fe d rec isK rules vE).run a2 = .ok (v, a') →
        ViewFound fe v := by
      intro vE a2 hf h
      split at h
      · obtain ⟨b, _, -, h⟩ := AM.run_bind_ok' h
        split at h
        · exact prepareMajorProof_found hf h
        · rw [AM.run_pure_ok h]; exact hf
      · exact prepareMajorProof_found hf h
    obtain ⟨vE, a2, h2, h⟩ := AM.run_bind_ok' h
    exact tail _ _ (majorToCtor_found h2) h

/-- **What `iota_rec_major`'s errors assume** at L fuel `n`: the knot's slots', the verdict
closure, `prepare_major`'s and `iota_rec_fire`'s claims. -/
structure MajorG (p : Prog) (n : Nat) : Prop where
  knot : KnotUpToE p n
  nv : closedNV p L.Checker.nvFns = true
  pm : PrepareMajorE p
  fire : IotaRecFireE p

/-- **`iota_rec_major` refines `iotaRecMajorT`, both outcomes**: the errors are `prepare_major`'s
and `iota_rec_fire`'s. -/
theorem major_ref (p : Prog) (hp : IotaRecProg' p) (hc : IotaCallees p)
    (hw : WhnfCallees p) (hmtc : MajorToCtorOK p)
    (hEI : ErecKeptInst p) (hER : ErecKeptRec p) (hEK : ErecKeptKnot p)
    (n : Nat) (hk : KnotUpTo p n) (F : Nat) (hnF : n ≤ F) (hn62 : n ≤ 2 ^ 62)
    (s₀ : St) (a₀ : AState) (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv)
    (MM : ModeMaps) (eb mode d c us recP so sn e ne : Word) (cv : IConstantVal) (rules : List IRecRule)
    (xs : Array EIdx) (hS : CoreS dn s₀.mem a₀ vis fe MM eb) (hm4 : mode < 4)
    (hebm : eb = (mode >>> 1) &&& 1) (hcw : HW c) (hus : HW us) (he : HW e)
    (hcv : decCV (erecP s₀.mem) (recP.toNat + CI.cv.toNat) = some cv)
    (hrules : decRules (erecP s₀.mem) (erRd s₀.mem (recP + CI.recRulesOff)).toNat
      (erRd s₀.mem (recP + CI.recRulesLen)).toNat = some rules)
    (hrecF : ∃ cr mI rP isK, fe.find? cr = some (.recInfo cv mI rP isK rules))
    (hsa : SpineR s₀.mem so sn xs) (hsat : so.toNat + sn.toNat ≤ (spTop s₀.mem).toNat)
    (hmI : (erRd s₀.mem (recP + CI.recMajor)).toNat + 1 = sn.toNat) :
    RefE (MajorG p n) (irMajorE p (n + 1) s₀.mem mode vis d c us recP so sn e ne)
      (iotaRecMajorT (decMode mode) (coreKnot (decMode mode) (decEager mode) fe id F) fe d.toNat (decI c) (decI us)
        cv (erRd s₀.mem (recP + CI.recMajor)).toNat (erRd s₀.mem (recP + CI.recPrefix)).toNat
        (erRd s₀.mem (recP + CI.recIsK) != 0) rules xs.toList (decE e) ne.toNat) a₀ (CorePost decOptR dn s₀.mem vis fe MM eb ResW) := by
  simp only [irMajorE]
  have hspn := hS.spn
  obtain ⟨-, -, hlps, -, -, -⟩ := decCV_rd_ci (erRdOK s₀.mem) hcv
  cases n with
  | zero => rw [callW_zero, liftE_none, irMajorE.k_intern_bvar.eq_1]; exact RefE.of_cls0 (by simp)
  | succ N =>
  unfold iotaRecMajorT
  -- `bvar 0`
  refine RefE.bindLift (fun _ => rfl) fun rb m1 c0 => ?_
  obtain ⟨hrun0, hS1, hSt1, -, hspn1⟩ := irCallW_internBVar p hp (N + 1) hS 0 rb m1 c0
  have k1 := hER.all (by simp [iotaKeptFns]) c0
  refine ⟨_, _, hrun0, ?_⟩
  simp only [irMajorE.k_intern_bvar, erRd_congr k1.1 k1.2.1, hspn1]
  -- the major
  have hmIl : (erRd s₀.mem (recP + CI.recMajor)).toNat < sn.toNat := by omega
  have hmw : so + erRd s₀.mem (recP + CI.recMajor) = so + (erRd s₀.mem (recP + CI.recMajor)).toNat.toUInt64 := by
    rw [L.toUInt64_toNat]
  have hmaj : HW (rdW (s₀.mem.arr64 SPN) (so + erRd s₀.mem (recP + CI.recMajor))) := by
    have := hsa.lt _ hmIl; unfold HW; rw [hmw]; exact this
  have hgetD : xs.toList.getD (erRd s₀.mem (recP + CI.recMajor)).toNat (decE (rb.headD 0)) =
      decE (rdW (s₀.mem.arr64 SPN) (so + erRd s₀.mem (recP + CI.recMajor))) := by
    have hsz := hsa.size
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hsz]; exact hmIl),
      Option.getD_some]
    have := hsa.get _ (by rw [hsz]; exact hmIl)
    simp only [Array.getElem_toList]
    rw [this, hmw]; rfl
  rw [hgetD]
  have hrules1 : decRules (erecP m1) (erRd s₀.mem (recP + CI.recRulesOff)).toNat (erRd s₀.mem (recP + CI.recRulesLen)).toNat =
      some rules := by rw [k1.2.2.2]; exact hrules
  rcases c1 : callE p (N + 1) "prepare_major" [mode, vis, d, c, erRd s₀.mem (recP + CI.recIsK),
      erRd s₀.mem (recP + CI.recRulesOff), erRd s₀.mem (recP + CI.recRulesLen),
      rdW (s₀.mem.arr64 SPN) (so + erRd s₀.mem (recP + CI.recMajor))] m1 with e1' | ⟨rm, m2⟩
  · exact RefE.bind_left fun hG => CoreSpecE.of_callE (hG.pm N (hk.mono (by omega))
      (hG.knot.mono (by omega)) F (by omega) (by omega) ⟨m1, Locals.init []⟩ _ dn vis fe MM eb mode d c
      (erRd s₀.mem (recP + CI.recIsK)) (erRd s₀.mem (recP + CI.recRulesOff)) (erRd s₀.mem (recP + CI.recRulesLen))
      (rdW (s₀.mem.arr64 SPN) (so + erRd s₀.mem (recP + CI.recMajor))) rules hS1 hm4 hebm hmaj hrules1) c1
  have hpm := prepareMajor_refines' p hp.toIotaProg4 hc hmtc hER N (hk.mono (by omega)) F
    (by omega) (by omega) ⟨m1, Locals.init []⟩ _ dn vis fe MM eb mode d c (erRd s₀.mem (recP + CI.recIsK))
    (erRd s₀.mem (recP + CI.recRulesOff)) (erRd s₀.mem (recP + CI.recRulesLen))
    (rdW (s₀.mem.arr64 SPN) (so + erRd s₀.mem (recP + CI.recMajor))) rules hS1 hm4 hebm hmaj
  obtain ⟨hrun1, ⟨M2, hS2, hK2, hSt2⟩, hr1⟩ := CoreSpec.run (hpm hrules1) (callW_of_callE c1)
  have hfound := prepareMajor_found hrun1
  have k2 := erecKeep_trans (hER.all (by simp [iotaKeptFns]) (callW_of_callE c1)) k1
  refine RefE.bind_right hrun1 ?_
  simp only [irMajorE.k_prepare_major]
  have hSt12 := hSt1.trans hSt2
  have hpost : ∀ (a : AState), CoreAfter dn s₀.mem m2 a vis fe MM eb →
      CorePost decOptR dn s₀.mem vis fe MM eb ResW ([0, 0], m2) none a :=
    fun a h => ⟨h, rfl, ⟨by show HW (0 : Word); unfold HW; decide, by show HW (0 : Word); unfold HW; decide⟩⟩
  obtain ⟨hlen, hw1, hw2, hw3, hq⟩ := hr1
  by_cases v0 : rm.headD 0 = 0
  · rw [ite_eq_left v0]
    have : decMV m1 rm = .stuck (decE (rm.getD 1 0)) := by unfold decMV; dsimp only; rw [ite_eq_left v0]
    simp only [this]
    exact RefE.ret rfl (hpost _ ⟨M2, hS2, hK2, hSt12⟩)
  rw [ite_eq_right v0]
  obtain ⟨cvj, cnP, cnF, ind, hci⟩ := hq v0
  have hview : decMV m1 rm = .ctor (decE (rm.getD 1 0)) (decI (rm.getD 2 0)) (decI (rm.getD 3 0)) cvj cnP cnF ind := by
    unfold decMV; simp only [v0, ↓reduceIte, hci]
  have hfind := hfound _ _ _ _ _ _ _ hview
  rw [k1.2.2.2] at hci
  simp only [hview]
  have hg1 : rm.getD 1 0 = rm.tail.headD 0 := by
    match rm, hlen with | [_, _, _, _, _], _ => rfl
  have hg2 : rm.getD 2 0 = rm.tail.tail.headD 0 := by
    match rm, hlen with | [_, _, _, _, _], _ => rfl
  have hg3 : rm.getD 3 0 = rm.tail.tail.tail.headD 0 := by
    match rm, hlen with | [_, _, _, _, _], _ => rfl
  have hg4 : rm.getD 4 0 = rm.tail.tail.tail.tail.headD 0 := by
    match rm, hlen with | [_, _, _, _, _], _ => rfl
  rw [hg1] at hw1 ⊢; rw [hg2] at hw2 ⊢; rw [hg3] at hw3 ⊢; rw [hg4] at hci
  simp only [erRd_congr k2.1 k2.2.1]
  -- the rule
  have hrules2 : decRules (erecP m2) (erRd s₀.mem (recP + CI.recRulesOff)).toNat (erRd s₀.mem (recP + CI.recRulesLen)).toNat =
      some rules := by rw [k2.2.2.2]; exact hrules
  refine RefE.onlySim (fun _ => rfl) (fun _ _ h => h) fun rr m6 c5 => ?_
  obtain ⟨t5, ht5, hm6, -, hfr⟩ := triple_of_callW
    (findRule_refines p hp.findRule (N + 1) ⟨m2, Locals.init []⟩ _ _ _ rules hw2 hrules2) c5
  have hm6' : m2 = m6 := hm6.symm.trans ht5
  subst hm6'
  dsimp only [irMajorE.k_find_rule]
  by_cases g0 : rr.headD 0 = 0
  · rw [ite_eq_left g0, hfr]
    simp only [decRuleAt, g0, ↓reduceIte]
    exact RefE.ret rfl (hpost _ ⟨M2, hS2, hK2, hSt12⟩)
  rw [ite_eq_right g0]
  obtain ⟨rule, hdr⟩ := findRule_found p hp.findRule (N + 1) m2 _ _ _ rules hrules2 rr m2 c5 g0
  have hfrs : findRule rules (decI (rm.tail.tail.headD 0)) = some rule := by
    rw [hfr]; simp only [decRuleAt, g0, ↓reduceIte, hdr]
  rw [k2.2.2.2] at hdr
  rw [hfrs]
  obtain ⟨hmem, -⟩ := findRule_mem _ _ _ hfrs
  have hfe : FireEnv fe cv.levelParams rule cvj := by
    obtain ⟨cr, mI, rP, isK, hfr⟩ := hrecF
    exact ⟨⟨cr, cv, mI, rP, isK, rules, hfr, rfl, hmem⟩, ⟨_, _, _, _, hfind⟩⟩
  have hsa2 := hsa.keep hSt12.size hSt12.below hsat hspn
  have hsat2 : so.toNat + sn.toNat ≤ (spTop m2).toNat := by rw [hSt12.1]; exact hsat
  -- the fire
  rcases c6 : callE p (N + 1) "iota_rec_fire" [mode, vis, d, c, us, recP, so, rm.tail.tail.tail.headD 0,
      rm.tail.tail.tail.tail.headD 0, rr.tail.headD 0, rm.tail.headD 0, e, ne] m2 with e6 | ⟨rf, m7⟩
  · intro hG
    have h := hG.fire N (hk.mono (by omega)) (hG.knot.mono (by omega)) F (by omega) (by omega)
      ⟨m2, Locals.init []⟩ _ dn vis fe M2 eb mode d c us recP so (rm.tail.tail.tail.headD 0)
      (rm.tail.tail.tail.tail.headD 0) (rr.tail.headD 0) (rm.tail.headD 0) sn e ne cv.levelParams rule cvj cnP
      cnF ind xs hS2 hm4 hebm hcw hus hw3 hw1 he
    rw [k2.2.2.1, k2.2.2.2] at h
    exact CoreSpecE.of_callE (h hlps hdr hci hfe hsa2 hsat2 hmI) c6
  have hfi := iotaRecFire_refines' p hp hc hw hEI hER hEK N (hk.mono (by omega)) F (by omega)
    (by omega) ⟨m2, Locals.init []⟩ _ dn vis fe M2 eb mode d c us recP so (rm.tail.tail.tail.headD 0)
    (rm.tail.tail.tail.tail.headD 0) (rr.tail.headD 0) (rm.tail.headD 0) sn e ne cv.levelParams rule cvj cnP cnF
    ind xs hS2 hm4 hebm hcw hus hw3 hw1 he
  rw [k2.2.2.1, k2.2.2.2] at hfi
  obtain ⟨hrun6, ⟨M6, hS6, hK6, hSt6⟩, hr6⟩ := CoreSpec.run (hfi hlps hdr hci hfe hsa2 hsat2 hmI)
    (callW_of_callE c6)
  dsimp only [irMajorE.k_iota_rec_fire]
  refine RefE.ret hrun6 ⟨⟨M6, hS6, hK2.trans hK6, hSt12.trans hSt6⟩, ?_, ?_⟩
  · simp only [decOptR]; rfl
  · unfold ResW at hr6 ⊢; exact hr6

/-- **`iota_rec_major` refines `iotaRecMajorT`** (`major_ref`'s ok half). -/
theorem iotaRecMajor_refines' (p : Prog) (hp : IotaRecProg' p) (hc : IotaCallees p)
    (hw : WhnfCallees p) (hmtc : MajorToCtorOK p)
    (hEI : ErecKeptInst p) (hER : ErecKeptRec p) (hEK : ErecKeptKnot p) :
    ∀ (n : Nat), KnotUpTo p n → ∀ (F : Nat), n ≤ F → n ≤ 2 ^ 62 →
    ∀ (s₀ : St) (a₀ : AState) (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv)
    (MM : ModeMaps) (eb mode d c us recP so sn e ne : Word) (cv : IConstantVal) (rules : List IRecRule)
    (xs : Array EIdx),
    CoreS dn s₀.mem a₀ vis fe MM eb → mode < 4 → eb = (mode >>> 1) &&& 1 → HW c → HW us → HW e →
    decCV (erecP s₀.mem) (recP.toNat + CI.cv.toNat) = some cv →
    decRules (erecP s₀.mem) (erRd s₀.mem (recP + CI.recRulesOff)).toNat
      (erRd s₀.mem (recP + CI.recRulesLen)).toNat = some rules →
    (∃ cr mI rP isK, fe.find? cr = some (.recInfo cv mI rP isK rules)) →
    SpineR s₀.mem so sn xs → so.toNat + sn.toNat ≤ (spTop s₀.mem).toNat →
    (erRd s₀.mem (recP + CI.recMajor)).toNat + 1 = sn.toNat →
    CoreSpec p (n + 1) "iota_rec_major" [mode, vis, d, c, us, recP, so, sn, e, ne]
      (iotaRecMajorT (decMode mode) (coreKnot (decMode mode) (decEager mode) fe id F) fe d.toNat (decI c) (decI us)
        cv (erRd s₀.mem (recP + CI.recMajor)).toNat (erRd s₀.mem (recP + CI.recPrefix)).toNat
        (erRd s₀.mem (recP + CI.recIsK) != 0) rules xs.toList (decE e) ne.toNat) decOptR s₀ a₀ dn vis fe MM eb ResW :=
  fun n hk F hnF hn62 s₀ a₀ dn vis fe MM eb mode d c us recP so sn e ne cv rules xs hS hm4 hebm hcw hus he hcv
      hrules hrecF hsa hsat hmI =>
    RefE.coreSpec (irMajorE_spec p hp.major (n + 1) s₀ mode vis d c us recP so sn e ne)
      (major_ref p hp hc hw hmtc hEI hER hEK n hk F hnF hn62 s₀ a₀ dn vis fe MM eb mode d c us
        recP so sn e ne cv rules xs hS hm4 hebm hcw hus he hcv hrules hrecF hsa hsat hmI)

end L.Arena
