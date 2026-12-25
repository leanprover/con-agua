module

public import ConAgua.Arena.QuotRecT
public import ConAgua.Arena.QuotFns
public import ConAgua.Arena.IndPartsSpec.PlW
public import ConAgua.Arena.IndSumSpec.Row
public import ConAgua.Arena.TwinStep
public import ConRon.Bridge.Checker.Basis
public import ConAgua.Arena.DeclCanonEq
public import ConAgua.Arena.DeclCanonSpec
public import ConAgua.Rom.CIReadSpec
import ConAgua.Arena.DecRBlk
import ConAgua.Arena.IlpRd
import ConAgua.Arena.IndexLoops
import all ConAgua.Arena.BasisL
import ConAgua.Arena.RecCheckSpec.ErToIwWStage
import ConAgua.Arena.RecLayout.CIDec

@[expose] public section

/-!
# A pin at a stream's names: `cv_at_lps`, `ci_at_lps`, `quot_pin_hit`, `quot_at` (lane `ronsync2`, stage 3)

`cv_at_lps(d, c + 1, po, pl)` writes `IConstantVal.atLps cv ps` (`cv` the record `c`'s, `ps` the
`EREC` name slice `(po, pl)`) as the 4 words at `d`, a region its caller allocated: `er_to_iw` and
`param_levels` (`plW_sim`; the twin's `paramLevels` an interning step, `paramLevels_run`, so
`TwinOK` by `TwinOK.of_istep`), `inst_lp` under `CoreS` (`InstLPOK`, `StageT.of_core`), then the
words (`wrER_fresh`: the region above the base state's top, `EnvR` from the base).
-/

open ConRon.Arena

namespace L.Ind

open L.Arena

/-- The lookups and program facts the pins at a stream's names need. -/
structure QuotAtProg (p : Prog) : Prop where
  cvAt : p.lookup "cv_at_lps" = some cvAtLps
  iwAlloc : p.lookup "iw_alloc" = some iwAlloc
  erCopy : p.lookup "er_copy" = some erCopy
  erToIw : p.lookup "er_to_iw" = some erToIw
  iwCopy : p.lookup "iw_copy" = some iwCopy
  slCons : p.lookup "sl_cons" = some slCons
  slGet : p.lookup "sl_get" = some slGet
  paramFind : p.lookup "param_find" = some paramFind
  paramPush : p.lookup "param_push" = some paramPush
  internParam : p.lookup "intern_param" = some internParam
  plGo : p.lookup "param_levels_go" = some paramLevelsGoL
  pl : p.lookup "param_levels" = some paramLevelsL
  il : IlF p
  erPut : p.lookup "erec_put" = some erecPut
  erAlloc : p.lookup "erec_alloc" = some erecAlloc
  instLP : InstLPOK p
  core : CoreStageClosed p
  coreErec : closedA p coreErecA coreErecC coreFns = true
  quot : QuotClosed p
  plc : PlClosed p
  qph : p.lookup "quot_pin_hit" = some quotPinHitL
  qpha : p.lookup "quot_pin_hit_at" = some quotPinHitAtL
  qpof : p.lookup "quot_pin_of" = some quotPinOfL
  qlift : p.lookup "quot_lifted" = some quotLiftedL
  qsl : p.lookup "quot_stored_lifted" = some quotStoredLiftedL
  qfo : p.lookup "quot_form_ok" = some quotFormOkL
  pa : p.lookup "pin_at" = some pinAtL
  basis : BasisProg p
  cvLps : p.lookup "cv_lps" = some cvLps
  slContains : p.lookup "sl_contains" = some slContains
  slNodup : p.lookup "sl_nodup" = some slNodup
  canon : CanonProg p
  qat : p.lookup "quot_at" = some L.Ind.quotAt

section
variable {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv}

/-- **`StageT` across `param_levels`**: its `StageR` post, the twin's interning step, the frame
(`plFns` leaves the core memos, the pins and the records alone). -/
theorem StageT.of_pl {m m' : Mem} {a a' : AState} (hT : StageT dn vis fe m a)
    (hS : StageR vis fe m' a') (hs : ConRon.Bridge.Frontend.IStepS a a')
    (hf : MemFrame plA plC m m') : StageT dn vis fe m' a' := by
  have na : ∀ b ∈ plBad, b ∉ plA := fun _ h => plA_not h
  have nc : ∀ x ∈ plBadC, x ∉ plC := fun _ h => plC_not h
  refine ⟨hS, hT.twin.of_istep hs (by rw [hf.size]; exact hT.twin.erec)
    (by rw [hf.size]; exact hT.twin.spn) (by rw [hf.size]; exact hT.twin.bstk)
    (hT.twin.memos.frame hf ⟨na _ (by simp [plBad]), na _ (by simp [plBad])⟩
      ⟨nc _ (by simp [plBadC]), nc _ (by simp [plBadC])⟩
      ⟨na _ (by simp [plBad]), na _ (by simp [plBad]), na _ (by simp [plBad])⟩
      ⟨nc _ (by simp [plBadC]), nc _ (by simp [plBadC]), nc _ (by simp [plBadC])⟩
      ⟨na _ (by simp [plBad]), na _ (by simp [plBad]), na _ (by simp [plBad])⟩
      ⟨nc _ (by simp [plBadC]), nc _ (by simp [plBadC]), nc _ (by simp [plBadC])⟩
      (na _ (by simp [plBad])) (nc _ (by simp [plBadC]))), ?_⟩
  have hP : m'.arr64 PINS = m.arr64 PINS := hf.arr PINS (na _ (by simp [plBad])) (by decide)
  simp only [pinW, hP]; exact hT.flag

/-- **`StageT` across record words** (`wrER`): the `StageR` after it, the twin unchanged. -/
theorem StageT.of_wrER {m : Mem} {a : AState} {d : Word} {ws : List Word}
    (hT : StageT dn vis fe m a) (hS : StageR vis fe (wrER m d ws) a) :
    StageT dn vis fe (wrER m d ws) a := by
  have hf := (wrER_frame ws m d).mono (C' := [129, 130]) (fun _ h => h) (by simp)
  refine ⟨hS, hT.twin.frame hf (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), ?_⟩
  have hP : (wrER m d ws).arr64 PINS = m.arr64 PINS := hf.arr PINS (by decide) (by decide)
  simp only [pinW, hP]; exact hT.flag

/-- **`StageT` across a record's image** (`wrERo`): the `StageR` after it, the twin unchanged. -/
theorem StageT.of_wrERo {m : Mem} {a : AState} {d : Word} {ws : List (Option Word)}
    (hT : StageT dn vis fe m a) (hS : StageR vis fe (wrERo m d ws) a) :
    StageT dn vis fe (wrERo m d ws) a := by
  have hf := (wrERo_frame ws m d).mono (C' := [129, 130]) (fun _ h => h) (by simp)
  refine ⟨hS, hT.twin.frame hf (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide), ?_⟩
  have hP : (wrERo m d ws).arr64 PINS = m.arr64 PINS := hf.arr PINS (by decide) (by decide)
  simp only [pinW, hP]; exact hT.flag

end

/-- `erec_put` as a call. -/
theorem callW_erecPut {p : Prog} (hp : p.lookup "erec_put" = some erecPut) {n : Nat} {a v : Word}
    {m m' : Mem} {r : List Word} (h : callW p n "erec_put" [a, v] m = some (r, m')) :
    m' = erecPutMem m a v := by
  obtain ⟨s', rfl, -, h1, -⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩) (erecPut_specW p hp n _ a v) h
  exact h1

theorem word_add21 (d : Word) : d + 2 + 1 = d + 3 := by rw [UInt64.add_assoc]; rfl

theorem c129_coreErecC : (129 : Word) ∉ coreErecC := by
  intro hmem
  simp only [coreErecC, List.mem_map, List.mem_filter, List.mem_range] at hmem
  obtain ⟨x, ⟨hx, hne⟩, e⟩ := hmem
  have := congrArg UInt64.toNat e
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', decide_eq_true_eq] at this hne
  have h129 : (129 : Word).toNat = 129 := rfl
  have h130 : (130 : Word).toNat = 130 := rfl
  omega
theorem c130_coreErecC : (130 : Word) ∉ coreErecC := by
  intro hmem
  simp only [coreErecC, List.mem_map, List.mem_filter, List.mem_range] at hmem
  obtain ⟨x, ⟨hx, hne⟩, e⟩ := hmem
  have := congrArg UInt64.toNat e
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', decide_eq_true_eq] at this hne
  have h129 : (129 : Word).toNat = 129 := rfl
  have h130 : (130 : Word).toNat = 130 := rfl
  omega

theorem instLp_core : "inst_lp" ∈ coreFns := List.elem_iff.mp (by decide)
theorem instLp_stageCore : "inst_lp" ∈ stageCoreFns :=
  mem_stageCoreFns (List.mem_append_right _ instLp_core) (by simp [coreLeafOnly])

section cv
variable {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv}

/-- **`cv_at_lps(d, c + 1, po, pl)` refines `cv.atLps ps`** (`cv` the record `c`'s constant value,
`ps` the name slice `(po, pl)` at a base state `m₀` whose top is at or below `d`): `StageT` after,
the growth and the frame from the base, the written value at `d`, every other address as before. -/
theorem cvAtLps_sim {p : Prog} (hP : QuotAtProg p) (n : Nat) {m₀ m : Mem} {a₀ a : AState}
    (h₀ : StageR vis fe m₀ a₀) (hT : StageT dn vis fe m a) (hok : ConRon.Bridge.StateOK a)
    (hf : MemFrame quotA quotC m₀ m) (hg : IWGrow m₀ m)
    {d c po pl : Word} {cv : IConstantVal} {ps : List NIdx} {psv : List ConLeche.Name}
    (hd0 : erTopOf m₀ d ≤ erOff d) (hdt : erOff d + CV.size.toNat ≤ erTopOf m d)
    (hd41 : d.toNat < 2 ^ 41) (hcv : decCV (erecP m) (c.toNat + CI.cv.toNat) = some cv)
    (hps : hslice? (erecP m₀) po.toNat pl.toNat = some ps)
    (hden : ConRon.Arena.Frontend.denoteNList a.store.ns ps = some psv) :
    Sim (callW p n "cv_at_lps" [d, c + CI.cv, po, pl] m) (cv.atLps ps) a
      (fun _ cv' m' a' => StageT dn vis fe m' a' ∧ IWGrow m₀ m' ∧ MemFrame quotA quotC m₀ m' ∧
        decCV (erecP m') d.toNat = some cv' ∧
        (∀ i, (∀ j < CV.size.toNat, i % 2 ^ 41 ≠ (d.toNat + j) % 2 ^ 41) → erecP m' i = erecP m i) ∧
        erecP m' (d.toNat + CV.lpsOff.toNat) = some po ∧
        erecP m' (d.toNat + CV.lpsLen.toNat) = some pl ∧
        ∀ x, erTopOf m' x = erTopOf m x) := by
  intro r m' h
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (cvAtLps_specW p hP.cvAt n _ d (c + CI.cv) po pl) h
  cases n with
  | zero => simp [cvAtLpsW] at hW
  | succ n =>
  simp only [cvAtLpsW] at hW
  -- `er_to_iw(po, pl)`
  cases h1 : callW p n "er_to_iw" [po, pl] m with
  | none => rw [h1] at hW; simp [cvAtLpsW.k_er_to_iw] at hW
  | some x1 =>
  obtain ⟨r1, m1⟩ := x1
  rw [h1] at hW; simp only [cvAtLpsW.k_er_to_iw] at hW
  have hps' : hslice? (erecP m) po.toNat pl.toNat = some ps := ArrExt.hslice? hg.erecGrow.ext hps
  obtain ⟨s1, rfl, -, hW1⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (erToIw_specW p hP.iwAlloc hP.erCopy hP.erToIw n _ po pl) h1
  obtain ⟨hS1, hg1, hdl1, htop1, -⟩ := erToIwW_stage hW1 hT.stage hps'
  have hT1 : StageT dn vis fe s1.mem a := StageT.of_iw hT hS1 (erToIwW_iwFr hW1)
  obtain ⟨hpf1, he1⟩ := callW_plFrame hP.plc (by decide) h1
  have hqf1 := callW_quotFrame hP.quot (by decide) h1
  -- `param_levels(io, il)`
  cases h2 : callW p n "param_levels" [r1.headD 0, r1.tail.headD 0] s1.mem with
  | none => rw [h2] at hW; simp [cvAtLpsW.k_param_levels] at hW
  | some x2 =>
  obtain ⟨r2, m2⟩ := x2
  rw [h2] at hW; simp only [cvAtLpsW.k_param_levels] at hW
  obtain ⟨s2, rfl, -, hW2⟩ := triple_of_callW (s₀ := ⟨s1.mem, Locals.init []⟩)
    (plW_spec p hP.iwAlloc hP.iwCopy hP.slCons hP.slGet hP.paramFind hP.paramPush hP.internParam
      hP.plGo hP.pl hP.il n _ _ _) h2
  obtain ⟨us, a1, hrun1, hH, hus, hS2, hg2⟩ := plW_sim (k := n) hS1 hdl1 (by omega) r2 s2.mem hW2
  obtain ⟨hpf2, he2⟩ := callW_plFrame hP.plc (by decide) h2
  have hqf2 := callW_quotFrame hP.quot (by decide) h2
  obtain ⟨hst1, -⟩ := ConRon.Bridge.paramLevels_run hok hden hrun1
  have hT2 : StageT dn vis fe s2.mem a1 := StageT.of_pl hT1 hS2 hst1 hpf2
  -- `inst_lp(EREC⦃c + (CI.cv + CV.lpsOff)⦄, …, us, EREC⦃c + (CI.cv + CV.type)⦄)`, the record words
  -- unchanged so far
  have hpf12 := hpf1.trans hpf2
  have hr2 := erRd_congr (m := m) (m' := s2.mem) (hpf12.arr _ (plA_not (by simp [plBad])) (by decide))
    (hpf12.arr _ (plA_not (by simp [plBad])) (by decide))
  have he12 : erecP s2.mem = erecP m := by rw [he2, he1]
  simp only [hr2, UInt64.add_assoc] at hW
  obtain ⟨-, -, hlps, -, hty32, hty⟩ := decCV_rd_ci (erRdOK m) hcv
  cases h3 : callW p n "inst_lp" [erRd m (c + (CI.cv + CV.lpsOff)), erRd m (c + (CI.cv + CV.lpsLen)),
      r2.headD 0, erRd m (c + (CI.cv + CV.type))] s2.mem with
  | none => rw [h3] at hW; simp [cvAtLpsW.k_inst_lp] at hW
  | some x3 =>
  obtain ⟨r3, m3⟩ := x3
  rw [h3] at hW; simp only [cvAtLpsW.k_inst_lp] at hW
  obtain ⟨M, hC⟩ := hT2.core
  obtain ⟨s3, rfl, -, hok3, ⟨M', hC', -, -⟩, hres3, hrh3⟩ :=
    triple_of_callW (s₀ := ⟨s2.mem, Locals.init []⟩)
      (hP.instLP n ⟨s2.mem, Locals.init []⟩ a1 dn vis fe M 0 _ _ (r2.headD 0) _ cv.levelParams hC
        hty32 hH (by rw [he12]; exact hlps)) h3
  obtain ⟨hT3, hg3⟩ := StageT.of_core hP.core instLp_stageCore h3 hT2 hC'
  obtain ⟨hE3, hE13, hrd3, he3⟩ := callW_erec_closedT hP.coreErec instLp_core h3
  have hqf3 := callW_quotFrame hP.quot (by decide) h3
  have hr3 := fun x => (erRd_congr (m := s2.mem) (m' := s3.mem) hE3 hE13 x).trans (hr2 x)
  simp only [hr3] at hW
  -- the record's fields
  cases h4 : callW p n "erec_put" [d, erRd m (c + CI.cv)] s3.mem with
  | none => rw [h4] at hW; simp [cvAtLpsW.k_erec_put] at hW
  | some x4 =>
  obtain ⟨r4, m4⟩ := x4
  rw [h4] at hW; simp only [cvAtLpsW.k_erec_put] at hW
  cases h5 : callW p n "erec_put" [d + CV.lpsOff, po] m4 with
  | none => rw [h5] at hW; simp [cvAtLpsW.k_erec_put_2] at hW
  | some x5 =>
  obtain ⟨r5, m5⟩ := x5
  rw [h5] at hW; simp only [cvAtLpsW.k_erec_put_2] at hW
  cases h6 : callW p n "erec_put" [d + CV.lpsLen, pl] m5 with
  | none => rw [h6] at hW; simp [cvAtLpsW.k_erec_put_3] at hW
  | some x6 =>
  obtain ⟨r6, m6⟩ := x6
  rw [h6] at hW; simp only [cvAtLpsW.k_erec_put_3] at hW
  cases h7 : callW p n "erec_put" [d + CV.type, r3.headD 0] m6 with
  | none => rw [h7] at hW; simp [cvAtLpsW.k_erec_put_4] at hW
  | some x7 =>
  obtain ⟨r7, m7⟩ := x7
  rw [h7] at hW; simp only [cvAtLpsW.k_erec_put_4, Option.some.injEq, Prod.mk.injEq] at hW
  obtain ⟨-, rfl⟩ := hW
  rw [callW_erecPut hP.erPut h4] at h5
  rw [callW_erecPut hP.erPut h5] at h6
  rw [callW_erecPut hP.erPut h6] at h7
  rw [callW_erecPut hP.erPut h7]
  have hwr : erecPutMem (erecPutMem (erecPutMem (erecPutMem s3.mem d (erRd m (c + CI.cv))) (d + CV.lpsOff)
      po) (d + CV.lpsLen) pl) (d + CV.type) (r3.headD 0) =
      wrERo s3.mem d (CV.img (erRd m (c + CI.cv)) po pl (r3.headD 0)) := by
    -- the image's entries in order (the layout's numbers: a whole-record writer)
    simp [wrERo, CV.img, recImg, rec_unfold, List.replicate, UInt64.add_assoc]
  rw [hwr]
  -- the region and the words
  have hg3' : IWGrow m₀ s3.mem := hg.trans (hg1.trans (hg2.trans hg3))
  have hf3' : MemFrame quotA quotC m₀ s3.mem := ((hf.trans hqf1).trans hqf2).trans hqf3
  have htop : erTopOf m d ≤ erTopOf s3.mem d := by
    have hgm := hg1.trans (hg2.trans hg3)
    unfold erTopOf; split
    · exact hgm.er
    · exact hgm.er1
  obtain ⟨hSw, hgw, hfw, hrd, hout⟩ := wrERo_fresh h₀ (CV.img (erRd m (c + CI.cv)) po pl (r3.headD 0))
    s3.mem _ d hT3.stage hf3' hg3' hd0 (by rw [CV.img_length]; omega) hd41
  rw [CV.img_length] at hout
  obtain ⟨⟨w0, hw0, hw0l, hname⟩, -, -⟩ := decCV_words hcv
  have e0 : erRd m (c + CI.cv) = w0 := (erRdOK m).at CI.cv rfl hw0
  have hrun3 := L.Arena.AM.run_of_ok _ _ hok3
  rw [hres3] at hrun3
  refine ⟨⟨cv.name, ps, decH r3⟩, _, ?_, StageT.of_wrERo hT3 hSw, hgw, hfw, ?_, fun i hi => ?_,
    hrd _ _ (CV.img_lo ..), hrd _ _ (CV.img_ll ..), fun x => ?_⟩
  · simp only [IConstantVal.atLps, StateT.run_bind, hrun1, ← hus, hty, ← decE_eq, L.Arena.except_ok_bind, hrun3,
      StateT.run_pure]
    rfl
  · rw [hname, e0]
    rw [e0] at hrd hgw
    exact decCV_of_words ⟨hrd _ _ (CV.img_name ..), hrd _ _ (CV.img_lo ..), hrd _ _ (CV.img_ll ..),
      hrd _ _ (CV.img_ty ..)⟩ hw0l hrh3 (ArrExt.hslice? hgw.erecGrow.ext hps)
  · rw [hout i hi, he3, he12]
  · have hc3 := (run_memFrame hP.coreErec instLp_core (run_of_callW h3)).1
    have e129 : rdW (s3.mem.arr64 CTL) 129 = rdW (m.arr64 CTL) 129 := by
      rw [hc3.ctl 129 c129_coreErecC, hpf2.ctl 129 (plC_not (by simp [plBadC])),
        hpf1.ctl 129 (plC_not (by simp [plBadC]))]
    have e130 : rdW (s3.mem.arr64 CTL) 130 = rdW (m.arr64 CTL) 130 := by
      rw [hc3.ctl 130 c130_coreErecC, hpf2.ctl 130 (plC_not (by simp [plBadC])),
        hpf1.ctl 130 (plC_not (by simp [plBadC]))]
    simp only [erTopOf, erTop, erecTop1, wrERo_ctl, e129, e130]

end cv


section alloc
variable {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv}

/-- **`erec_alloc(k)` under `StageT`**: the tops moved, nothing else. -/
theorem erAlloc_stageT {m m' : Mem} {a : AState} {k q : Word} (h : erAllocW m k = some (q, m'))
    (hT : StageT dn vis fe m a) :
    StageT dn vis fe m' a ∧ IWGrow m m' ∧ erOff q = erTopOf m q ∧
      erTopOf m' q = erTopOf m q + k.toNat ∧ q.toNat < 2 ^ 41 := by
  obtain ⟨hg, hf, hoff, htop, -, -, hq41, hW⟩ := erAllocW_spec h hT.stage.iw
  have hI : m'.arr64 IW = m.arr64 IW := hf.arr IW (by simp) (by decide)
  have hgI : IWGrow m m' :=
    { iw := by simp only [iwTop]; rw [hf.ctl 200 (by decide)]; exact Nat.le_refl _
      er := hg.top, iwGet := fun i _ => by rw [hI], erGet := hg.get, er1 := hg.top1
      er1Get := hg.get1 }
  have hfe : MemFrame [EREC, tier1 EREC] [129, 130] m m' := hf.mono (by simp) (fun _ h => h)
  refine ⟨⟨⟨CheckR.erGrow hT.stage.check hfe hg, hW⟩,
    hT.twin.frame hf (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩,
    hgI, hoff, htop, hq41⟩
  have hP : m'.arr64 PINS = m.arr64 PINS := hf.arr PINS (by simp) (by decide)
  simp only [pinW, hP]; exact hT.flag

theorem callW_erecAlloc {p : Prog} (hp : p.lookup "erec_alloc" = some erecAlloc) {n : Nat} {k : Word}
    {m m' : Mem} {r : List Word} (h : callW p n "erec_alloc" [k] m = some (r, m')) :
    erAllocW m k = some (r.headD 0, m') := by
  obtain ⟨s', rfl, -, h1⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩) (erecAlloc_specW p hp n _ k) h
  exact h1

end alloc

/-! ## `quot_pin_hit(k, q)` -/

/-- **The pinned quotient package's slot** (`quot_pin(k)`, the reader of the ROM's block 4) under
`StageT`: the record of the slot after it. The reader's statement is the pipeline's (lane
`ronsync2`, p3q); taken as a hypothesis here. -/
structure QuotPinSim (p : Prog) (dn : NIdx → Option ConLeche.Name) : Prop where
  qp : ∀ (n : Nat) (vis : Word) (fe : IFEnv) (m : Mem) (a : AState) (k : ConLeche.QuotKind),
    StageT dn vis fe m a → ConRon.Bridge.StateOK a →
    Sim (callW p n "quot_pin" [UInt64.ofNat k.slot] m) (ConRon.Arena.quotPin k) a
      (fun r ci m' a' => StageT dn vis fe m' a' ∧ IWGrow m m' ∧
        decCI (erecP m') (r.headD 0).toNat = some ci)
  ql : ∀ (n : Nat) (vis : Word) (fe : IFEnv) (m : Mem) (a : AState) (i : Nat), i < 2 →
    StageT dn vis fe m a → ConRon.Bridge.StateOK a →
    Sim (callW p n "rom_quot_lifted" [UInt64.ofNat i] m) (L.Ind.romQuotLiftedT i) a
      (fun r ci m' a' => StageT dn vis fe m' a' ∧ IWGrow m m' ∧
        decCI (erecP m') (r.headD 0).toNat = some ci)

/-- **`Quot`'s `sortZ` name has a handle** under the record pool's name decoder `dn` (a fact about
the startup store, state-free; the loop threads it from its start). -/
def QuotDn (dn : NIdx → Option ConLeche.Name) : Prop := ∃ k, dn k = some (.str .anonymous "u")

/-- The quotient readers' precondition from `QuotDn` and the decoder's agreement with the twin's
name store (`TwinMem.dnN`, i.e. `TwinOK.den.dnN`). -/
theorem QuotDn.namesDn {dn : NIdx → Option ConLeche.Name} {m : Mem} {a : AState}
    (hq : QuotDn dn) (hT : TwinMem dn m a) : L.Rom.NamesDn dn a L.Rom.quotNames := by
  intro x hx
  simp only [L.Rom.quotNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  obtain ⟨k, hk⟩ := hq
  exact ⟨k, hk, hT.dnN k _ hk⟩

/-- **`StageT` across a leaf** whose twin op is an interning step (`IStepS`): its `StageR` post, the
leaves' frame (the pins and the core memos kept). -/
theorem StageT.of_leafI {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv} {m m' : Mem}
    {a a' : AState} (hT : StageT dn vis fe m a) (hS : StageR vis fe m' a')
    (hs : ConRon.Bridge.Frontend.IStepS a a') (hf : MemFrame leafA leafC m m') :
    StageT dn vis fe m' a' := by
  refine ⟨hS, hT.twin.of_istep hs (by rw [hf.size]; exact hT.twin.erec)
    (by rw [hf.size]; exact hT.twin.spn) (by rw [hf.size]; exact hT.twin.bstk)
    (hT.twin.memos.frame hf leafA_memo leafC_memo leafA_walk leafC_walk leafA_lp leafC_lp leafA_hb leafC_hb), ?_⟩
  have hP : m'.arr64 PINS = m.arr64 PINS := hf.arr PINS leafA_pins (by decide)
  simp only [pinW, hP]; exact hT.flag

/-- **The slot reader refines `quotPin`**, from the quotient block reader's refinement
(`RomQuotRef`, `RomRefs.quot`), the leaves' write set (`rom_basis_decls` is a leaf) and `QuotDn`. -/
theorem quotPinSim_of {p : Prog} {dn : NIdx → Option ConLeche.Name}
    (hp : p.lookup "quot_pin" = some quotPin) (hR : ∀ vis fe, L.Rom.RomQuotRef p dn vis fe)
    (hRq : ∀ vis fe, L.Rom.RomQuotLiftedRef p dn vis fe)
    (hcl : LeafClosed p) (hq : QuotDn dn) : QuotPinSim p dn where
  ql n vis fe m a i hi hT hok := by
    intro r m' h
    have hiw : (UInt64.ofNat i : Word).toNat = i := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨ci, a1, hrun1, hS1, hg1, hD1⟩ :=
      hRq vis fe (UInt64.ofNat i) (by rw [hiw]; exact hi) n m a r m' hT.stage h
    rw [hiw] at hrun1
    have hs1 : ConRon.Bridge.Frontend.IStepS a a1 := by
      match i, hi, hrun1 with
      | 0, _, hrun1 => exact (ConRon.Bridge.internCI_fresh hok hrun1).1
      | 1, _, hrun1 => exact (ConRon.Bridge.internCI_fresh hok hrun1).1
    have hf1 : MemFrame leafA leafC m m' := (run_memFrame hcl (leaf_mem _ rfl) (run_of_callW h)).1
    have hD1' : decCI (erA (truncM m')) (r.headD 0).toNat = some ci := hD1
    rw [truncM_erA] at hD1'
    exact ⟨ci, a1, hrun1, hT.of_leafI hS1 hs1 hf1, hg1, hD1'⟩
  qp n vis fe m a k hT hok := by
    intro r m' h
    obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
      (quotPin_specW p hp n _ (UInt64.ofNat k.slot)) h
    cases n with
    | zero => simp [quotPinW] at hW
    | succ n =>
    simp only [quotPinW] at hW
    cases h1 : callW p n "rom_basis_decls" [4] m with
    | none => rw [h1] at hW; simp [quotPinW.k_rom_basis_decls] at hW
    | some x1 =>
    obtain ⟨r1, m1⟩ := x1
    rw [h1] at hW
    obtain ⟨blk, a1, hrun1, hS1, hg1, hD1⟩ :=
      hR vis fe n m a r1 m1 ⟨hT.stage, hok, hq.namesDn hT.twin.mem⟩ h1
    have hrun1' : ConRon.Arena.BasisKind.decls .quotK a = .ok (blk, a1) := hrun1
    obtain ⟨hs1, hden1⟩ := ConRon.Bridge.BasisKind.decls_run hok hrun1'
    have hf1 : MemFrame leafA leafC m m1 :=
      (run_memFrame hcl (leaf_mem _ rfl) (run_of_callW h1)).1
    have hT1 := hT.of_leafI hS1 hs1 hf1
    have hlen : blk.length = 5 := by
      rw [denoteCIList_length _ _ hden1]; decide
    have hk5 : k.slot < 5 := by cases k <;> decide
    obtain ⟨hDp, hbd⟩ := decRBlk_dec hD1 (by omega)
    have hl : (r1.tail.headD 0).toNat = 5 := by rw [← decPL_length m1 hDp, hlen]
    obtain ⟨v, hv, hx, hci⟩ := decPL_get' hDp k.slot (by omega)
    simp only [quotPinW.k_rom_basis_decls] at hW
    have hl5 : r1.tail.headD 0 = 5 := UInt64.toNat_inj.mp (by rw [hl]; rfl)
    have hks : (UInt64.ofNat k.slot : Word).toNat = k.slot := by
      rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
    rw [ite_eq_right (by rw [hl5, UInt64.le_iff_toNat_le, hks]; simp; omega), Option.some.injEq,
      Prod.mk.injEq] at hW
    obtain ⟨rfl, hm⟩ := hW
    rw [← hm]
    obtain ⟨w, hw, rfl⟩ : ∃ w, iwA m1 ((r1.headD 0).toNat + k.slot) = some w ∧ w.toNat = v := by
      simp only [iwN, nat?, Option.map_eq_some_iff] at hv; exact hv
    have htop : iwTop m1 < 2 ^ 64 := UInt64.toNat_lt_size _
    have hidx : (r1.headD 0 + UInt64.ofNat k.slot).toNat = (r1.headD 0).toNat + k.slot := by
      rw [UInt64.toNat_add, hks]; omega
    have ew : rdW (m1.arr64 IW) (r1.headD 0 + UInt64.ofNat k.slot) = w := by
      simp only [iwA, aread_apply] at hw; simp only [rdW, hidx, hw, Option.getD_some]
    refine ⟨blk[k.slot], a1, ?_, hT1, hg1, by rw [ew]; exact hci⟩
    have : blk.getD k.slot default = blk[k.slot] := by simp [List.getD, hx]
    simp only [ConRon.Arena.quotPin, StateT.run_bind]
    rw [show StateT.run (BasisKind.decls ConLeche.BasisKind.quotK) a = .ok (blk, a1) from hrun1',
      ← this]; rfl

section qph
variable {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv}

/-- **`quot_pin_hit_at(c, q)` refines `quotPinHitAt ci cv`** (`c` the pin's record): `cv`'s names
(`cv_lps`, `sl_nodup`), their count against the pin's, the pin at them (`erec_alloc`,
`cv_at_lps`) and the comparison (`cv_eq`). -/
theorem quotPinHitAt_sim {p : Prog} (hP : QuotAtProg p) (n : Nat) {m1 : Mem}
    {a1 : AState} {q c0 : Word} {cv : IConstantVal} {ci : IConstantInfo} {c : ConLeche.ConstantVal}
    (hT1 : StageT dn vis fe m1 a1) (hok : ConRon.Bridge.StateOK a1)
    (hci : decCI (erecP m1) c0.toNat = some ci)
    (hq1 : decCV (erecP m1) q.toNat = some cv)
    (hden : ConRon.Arena.Frontend.denoteCV a1.store cv = some c) :
    Sim (callW p n "quot_pin_hit_at" [c0, q] m1) (ConRon.Arena.quotPinHitAt ci cv) a1
      (fun r b m' a' => StageT dn vis fe m' a' ∧ IWGrow m1 m' ∧ (r.headD 0 ≠ 0 ↔ b = true)) := by
  intro r m' h
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m1, Locals.init []⟩)
    (quotPinHitAt_specW p hP.qpha n _ c0 q) h
  cases n with
  | zero => simp [quotPinHitAtW] at hW
  | succ n =>
  simp only [quotPinHitAtW] at hW
  have hpcv : decCV (erecP m1) (c0.toNat + CI.cv.toNat) = some ci.toConstantVal := decCI_cv hci
  -- `cv_lps(q)`
  cases h2 : callW p n "cv_lps" [q] m1 with
  | none => rw [h2] at hW; simp [quotPinHitAtW.k_cv_lps] at hW
  | some x2 =>
  obtain ⟨r2, m2⟩ := x2
  rw [h2] at hW; simp only [quotPinHitAtW.k_cv_lps] at hW
  obtain ⟨s2, rfl, -, hW2, hr2⟩ := triple_of_callW (s₀ := ⟨m1, Locals.init []⟩)
    (cvLps_specW p hP.iwAlloc hP.erCopy hP.erToIw hP.cvLps n _ q) h2
  cases n with
  | zero => exact absurd hW2 (by simp [L.Arena.cvLpsW])
  | succ n0 =>
  rw [L.Arena.cvLpsW_step] at hW2
  obtain ⟨-, -, hsl1, hlen1, -⟩ := decCV_rd (erRdOK m1) hq1
  obtain ⟨hS2, hg2, hdl2, htop2, -⟩ := erToIwW_stage hW2 hT1.stage hsl1
  have hT2 : StageT dn vis fe s2.mem a1 := StageT.of_iw hT1 hS2 (erToIwW_iwFr hW2)
  have hf2 := erToIwW_iwFr hW2
  have hrd2 := erRd_congr (m := m1) (m' := s2.mem) (hf2.arr _ (by decide) (by decide))
    (hf2.arr _ (by decide) (by decide))
  have he2 : erecP s2.mem = erecP m1 := erecP_frame hf2 (by decide) (by decide) (by decide) (by decide)
  -- `sl_nodup(io, il)`
  obtain ⟨ws, hws, hwsd, hwH⟩ := slR_of_decHL s2.mem _ _ _ hdl2
    (by have := (rdW (s2.mem.arr64 CTL) 200).toNat_lt; simp only [iwTop] at htop2; omega)
  simp only [UInt64.ofNat_toNat] at hws
  cases h3 : callW p (n0 + 1) "sl_nodup" [r2.headD 0, r2.tail.headD 0] s2.mem with
  | none => rw [h3] at hW; simp [quotPinHitAtW.k_sl_nodup] at hW
  | some x3 =>
  obtain ⟨r3, m3⟩ := x3
  obtain ⟨s3, rfl, -, hm3, hnd⟩ := triple_of_callW (s₀ := ⟨s2.mem, Locals.init []⟩)
    (slNodup_refines p hP.slContains hP.slNodup (n0 + 1) _ _ _ ws hws hwH) h3
  rw [h3] at hW; simp only [quotPinHitAtW.k_sl_nodup] at hW
  simp only [hm3, hrd2] at hW
  rw [← hwsd] at hnd
  obtain ⟨-, -, -, hplen, -, -⟩ := decCV_rd_ci (erRdOK m1) hpcv
  have hlen2 : cv.levelParams.length = (r2.tail.headD 0).toNat := hslice?_lenR hdl2
  have hcond : (r3.headD 0 ≠ 0 ∧ r2.tail.headD 0 = erRd m1 (c0 + (CI.cv + CV.lpsLen))) ↔
      (nameNodup cv.levelParams && cv.levelParams.length == ci.toConstantVal.levelParams.length) = true := by
    rw [Bool.and_eq_true, ← hnd, beq_iff_eq, hlen2, hplen, bne_iff_ne, ne_eq]
    exact and_congr_right fun _ => ⟨fun e => by rw [e], fun e => UInt64.toNat_inj.mp e⟩
  have hrunP : ∀ b a', (ConRon.Arena.quotPinHitAt ci cv).run a1 = .ok (b, a') ↔
      (if (nameNodup cv.levelParams && cv.levelParams.length == ci.toConstantVal.levelParams.length)
        then (do let x ← ci.toConstantVal.atLps cv.levelParams; pure (cv == x) : AM Bool)
        else pure false).run a1 = .ok (b, a') := by
    intro b a'
    simp only [ConRon.Arena.quotPinHitAt]
  by_cases hc : r3.headD 0 ≠ 0 ∧ r2.tail.headD 0 = erRd m1 (c0 + (CI.cv + CV.lpsLen))
  case neg =>
    rw [ite_eq_right hc] at hW
    simp only [Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, e⟩ := hW
    have e2 : s'.mem = s2.mem := by
      first | exact e.symm.trans hm3 | exact e.trans hm3 | exact e | exact e.symm
    have hc' := mt hcond.mpr hc
    refine ⟨false, a1, (hrunP _ _).mpr (by simp [hc']; rfl), ?_, ?_, by simp⟩
    · rw [e2]; exact hT2
    · rw [e2]; exact hg2
  rw [ite_eq_left_iff.mpr (fun h => absurd hc h)] at hW
  -- `erec_alloc(CV.size)`
  cases h4 : callW p (n0 + 1) "erec_alloc" [CV.size] s2.mem with
  | none => rw [h4] at hW; simp [quotPinHitAtW.k_erec_alloc] at hW
  | some x4 =>
  obtain ⟨r4, m4⟩ := x4
  rw [h4] at hW; simp only [quotPinHitAtW.k_erec_alloc] at hW
  have hA := callW_erecAlloc hP.erAlloc h4
  obtain ⟨hT4, hg4, hoff4, htop4, hq41⟩ := erAlloc_stageT hA hT2
  obtain ⟨-, hf4, -⟩ := erAllocW_spec hA hT2.stage.iw
  have hqf4 := callW_quotFrame hP.quot (by decide) h4
  have hrd4 := fun x => (erRd_congr (m := s2.mem) (m' := m4) (hf4.arr _ (by simp) (by decide))
    (hf4.arr _ (by simp) (by decide)) x).trans (hrd2 x)
  simp only [hrd4] at hW
  -- `cv_at_lps(a, c + CI.cv, EREC⦃q + CV.lpsOff⦄, EREC⦃q + CV.lpsLen⦄)`
  cases h5 : callW p (n0 + 1) "cv_at_lps" [r4.headD 0, c0 + CI.cv, erRd m1 (q + CV.lpsOff), erRd m1 (q + CV.lpsLen)] m4 with
  | none => rw [h5] at hW; simp [quotPinHitAtW.k_cv_at_lps] at hW
  | some x5 =>
  obtain ⟨r5, m5⟩ := x5
  rw [h5] at hW; simp only [quotPinHitAtW.k_cv_at_lps] at hW
  obtain ⟨cv', a2, hrun2, hT5, hg5, -, hdec5, -, -, -, -⟩ := cvAtLps_sim hP (n0 + 1) hT2.stage hT4 hok hqf4 hg4
    (d := r4.headD 0) (c := c0) (by rw [hoff4]; exact Nat.le_refl _) (by rw [htop4, hoff4]; simp) hq41
    (ArrExt.decCV (hg2.trans hg4).erecGrow.ext hpcv) (by rw [he2]; exact hsl1)
    (ConRon.Bridge.denoteCV_inv hden).2.1 r5 m5 h5
  -- `cv_eq(q, a)`
  cases h6 : callW p (n0 + 1) "cv_eq" [q, r4.headD 0] m5 with
  | none => rw [h6] at hW; simp [quotPinHitAtW.k_cv_eq] at hW
  | some x6 =>
  obtain ⟨r6, m6⟩ := x6
  obtain ⟨s6, rfl, -, hm6, hr6⟩ := triple_of_callW (s₀ := ⟨m5, Locals.init []⟩)
    (cvEq_spec' p hP.canon (n0 + 1) _ q (r4.headD 0)) h6
  rw [h6] at hW; simp only [quotPinHitAtW.k_cv_eq, Option.some.injEq, Prod.mk.injEq] at hW
  obtain ⟨rfl, e⟩ := hW
  have e2 : s'.mem = m5 := by
    first | exact e.symm.trans hm6 | exact e.trans hm6 | exact (hm6.symm.trans e).symm | exact hm6.symm.trans e
  have hq5 : decCV (erecP m5) q.toNat = some cv :=
    ArrExt.decCV hg5.erecGrow.ext (ArrExt.decCV hg2.erecGrow.ext hq1)
  have hb := cvEqB_ok (erRdOK m5) hq5 hdec5
  refine ⟨cv == cv', a2, (hrunP _ _).mpr ?_, ?_, ?_, ?_⟩
  · simp only [hcond.mp hc, ite_true, StateT.run_bind, hrun2, L.Arena.except_ok_bind, StateT.run_pure]
    rfl
  · rw [e2]; exact hT5
  · rw [e2]; exact hg2.trans hg5
  · simp only [List.headD_cons, hr6, hb, beq_iff_eq]
    by_cases hcc : cv = cv' <;> simp [hcc]


/-- **`quot_pin_of(l, k)` refines `quotPinOf (l != 0) k`**: a lifted pin from the ROM
(`rom_quot_lifted`) at `Quot` and `Quot.sound` in the lifted form, else the slot's pin. -/
theorem quotPinOf_sim {p : Prog} (hP : QuotAtProg p) (hQ : QuotPinSim p dn) (n : Nat) {m : Mem}
    {a : AState} (l : Word) (k : ConLeche.QuotKind) (hT : StageT dn vis fe m a)
    (hok : ConRon.Bridge.StateOK a) :
    Sim (callW p n "quot_pin_of" [l, UInt64.ofNat k.slot] m) (ConRon.Arena.quotPinOf (l != 0) k) a
      (fun r ci m' a' => StageT dn vis fe m' a' ∧ IWGrow m m' ∧
        decCI (erecP m') (r.headD 0).toNat = some ci) := by
  intro r m' h
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (quotPinOf_specW p hP.qpof n _ l (UInt64.ofNat k.slot)) h
  cases n with
  | zero => simp [quotPinOfW] at hW
  | succ n =>
  simp only [quotPinOfW] at hW
  have hrel : quotPinOfW.j1 p n (UInt64.ofNat k.slot) m = some (r, s'.mem) →
      ∃ ci a', (ConRon.Arena.quotPin k).run a = .ok (ci, a') ∧ StageT dn vis fe s'.mem a' ∧
        IWGrow m s'.mem ∧ decCI (erecP s'.mem) (r.headD 0).toNat = some ci := by
    intro hj
    simp only [quotPinOfW.j1, quotPinOfW.k_quot_pin] at hj
    cases h1 : callW p n "quot_pin" [UInt64.ofNat k.slot] m with
    | none => rw [h1] at hj; cases hj
    | some x1 =>
      obtain ⟨r1, m1⟩ := x1
      rw [h1] at hj; simp only [Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨ci, a1, hrun1, hT1, hg1, hci⟩ := hQ.qp n vis fe m a k hT hok r1 m1 h1
      obtain ⟨rfl, rfl⟩ := hj
      exact ⟨ci, a1, hrun1, hT1, hg1, by simpa using hci⟩
  have hlif : ∀ i : Nat, i < 2 →
      quotPinOfW.k_quot_pin p (callW p n "rom_quot_lifted" [UInt64.ofNat i] m) = some (r, s'.mem) →
      ∃ ci a', (L.Ind.romQuotLiftedT i).run a = .ok (ci, a') ∧ StageT dn vis fe s'.mem a' ∧
        IWGrow m s'.mem ∧ decCI (erecP s'.mem) (r.headD 0).toNat = some ci := by
    intro i hi hj
    simp only [quotPinOfW.k_quot_pin] at hj
    cases h1 : callW p n "rom_quot_lifted" [UInt64.ofNat i] m with
    | none => rw [h1] at hj; cases hj
    | some x1 =>
      obtain ⟨r1, m1⟩ := x1
      rw [h1] at hj; simp only [Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨ci, a1, hrun1, hT1, hg1, hci⟩ := hQ.ql n vis fe m a i hi hT hok r1 m1 h1
      obtain ⟨rfl, rfl⟩ := hj
      exact ⟨ci, a1, hrun1, hT1, hg1, by simpa using hci⟩
  by_cases hl : l = 0
  · rw [ite_eq_right (by simp [hl])] at hW
    obtain ⟨ci, a', h1, h2, h3, h4⟩ := hrel hW
    exact ⟨ci, a', by simpa [hl, ConRon.Arena.quotPinOf] using h1, h2, h3, h4⟩
  · rw [ite_eq_left hl] at hW
    have hb : (l != 0) = true := by simpa using hl
    rw [hb]
    cases k with
    | type =>
      rw [ite_eq_left (by decide)] at hW
      obtain ⟨ci, a', h1, h2, h3, h4⟩ := hlif 0 (by decide) hW
      exact ⟨ci, a', h1, h2, h3, h4⟩
    | sound =>
      rw [ite_eq_right (by decide), ite_eq_left (by decide)] at hW
      obtain ⟨ci, a', h1, h2, h3, h4⟩ := hlif 1 (by decide) hW
      exact ⟨ci, a', h1, h2, h3, h4⟩
    | ctor | lift | ind =>
      rw [ite_eq_right (by decide), ite_eq_right (by decide)] at hW
      obtain ⟨ci, a', h1, h2, h3, h4⟩ := hrel hW
      exact ⟨ci, a', h1, h2, h3, h4⟩

/-- **`quot_lifted(k, q)` refines `quotLifted k cv`**: at `Quot` and `Quot.sound` the lifted pin
(`quot_pin_of(1, k)`) and the match (`quot_pin_hit_at`); `0` at every other slot. -/
theorem quotLifted_sim {p : Prog} (hP : QuotAtProg p) (hQ : QuotPinSim p dn) (n : Nat) {m : Mem}
    {a : AState} {q : Word} {cv : IConstantVal} {c : ConLeche.ConstantVal} (k : ConLeche.QuotKind)
    (hT : StageT dn vis fe m a) (hok : ConRon.Bridge.StateOK a)
    (hq : decCV (erecP m) q.toNat = some cv)
    (hden : ConRon.Arena.Frontend.denoteCV a.store cv = some c) :
    Sim (callW p n "quot_lifted" [UInt64.ofNat k.slot, q] m) (ConRon.Arena.quotLifted k cv) a
      (fun r b m' a' => StageT dn vis fe m' a' ∧ IWGrow m m' ∧ (r.headD 0 ≠ 0 ↔ b = true)) := by
  intro r m' h
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (quotLifted_specW p hP.qlift n _ (UInt64.ofNat k.slot) q) h
  cases n with
  | zero => simp [quotLiftedW] at hW
  | succ n =>
  simp only [quotLiftedW] at hW
  have hk : (UInt64.ofNat k.slot = 0 ∨ UInt64.ofNat k.slot = 4) ↔ (k = .type ∨ k = .sound) := by
    cases k <;> decide
  by_cases hts : k = .type ∨ k = .sound
  · rw [ite_eq_left (hk.mpr hts)] at hW
    cases h1 : callW p n "quot_pin_of" [1, UInt64.ofNat k.slot] m with
    | none => rw [h1] at hW; simp [quotLiftedW.k_quot_pin_of] at hW
    | some x1 =>
    obtain ⟨r1, m1⟩ := x1
    rw [h1] at hW; simp only [quotLiftedW.k_quot_pin_of] at hW
    obtain ⟨ci, a1, hrun1, hT1, hg1, hci⟩ := quotPinOf_sim hP hQ n 1 k hT hok r1 m1 h1
    have hrun1' : (ConRon.Arena.quotPinOf true k).run a = .ok (ci, a1) := hrun1
    obtain ⟨hst1, -⟩ := ConRon.Bridge.quotPinOf_run hok hrun1'
    cases h2 : callW p n "quot_pin_hit_at" [r1.headD 0, q] m1 with
    | none => rw [h2] at hW; simp [quotLiftedW.k_quot_pin_hit_at] at hW
    | some x2 =>
    obtain ⟨r2, m2⟩ := x2
    rw [h2] at hW; simp only [quotLiftedW.k_quot_pin_hit_at, Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨b, a2, hrun2, hT2, hg2, hb⟩ := quotPinHitAt_sim hP n hT1 hst1.ok hci
      (ArrExt.decCV hg1.erecGrow.ext hq) (ConRon.Bridge.denoteCV_ext hden hst1.ext) r2 m2 h2
    obtain ⟨rfl, rfl⟩ := hW
    refine ⟨b, a2, ?_, hT2, hg1.trans hg2, by simpa using hb⟩
    rcases hts with rfl | rfl <;>
      simp only [ConRon.Arena.quotLifted, StateT.run_bind, hrun1', L.Arena.except_ok_bind, hrun2]
  · rw [ite_eq_right (fun h => hts (hk.mp h))] at hW
    simp only [Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, hm⟩ := hW
    rw [← hm]
    refine ⟨false, a, ?_, hT, IWGrow.refl m, by simp⟩
    cases k <;> first | exact absurd (Or.inl rfl) hts | exact absurd (Or.inr rfl) hts | rfl

/-- **`quot_pin_hit(k, q)` refines `quotPinHit k cv`**: the form `cv` declares (`quot_lifted`), its
pin (`quot_pin_of`) and the match (`quot_pin_hit_at`). -/
theorem quotPinHit_sim {p : Prog} (hP : QuotAtProg p) (hQ : QuotPinSim p dn) (n : Nat) {m : Mem}
    {a : AState} {q : Word} {cv : IConstantVal} {c : ConLeche.ConstantVal} (k : ConLeche.QuotKind)
    (hT : StageT dn vis fe m a) (hok : ConRon.Bridge.StateOK a) (hr : ConRon.Bridge.ReadOK a)
    (hq : decCV (erecP m) q.toNat = some cv)
    (hden : ConRon.Arena.Frontend.denoteCV a.store cv = some c) :
    Sim (callW p n "quot_pin_hit" [UInt64.ofNat k.slot, q] m) (ConRon.Arena.quotPinHit k cv) a
      (fun r b m' a' => StageT dn vis fe m' a' ∧ IWGrow m m' ∧ (r.headD 0 ≠ 0 ↔ b = true)) := by
  intro r m' h
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (quotPinHit_specW p hP.qph n _ (UInt64.ofNat k.slot) q) h
  cases n with
  | zero => simp [quotPinHitW] at hW
  | succ n =>
  simp only [quotPinHitW] at hW
  cases h1 : callW p n "quot_lifted" [UInt64.ofNat k.slot, q] m with
  | none => rw [h1] at hW; simp [quotPinHitW.k_quot_lifted] at hW
  | some x1 =>
  obtain ⟨r1, m1⟩ := x1
  rw [h1] at hW; simp only [quotPinHitW.k_quot_lifted] at hW
  obtain ⟨b1, a1, hrun1, hT1, hg1, hb1⟩ := quotLifted_sim hP hQ n k hT hok hq hden r1 m1 h1
  obtain ⟨hs1, -⟩ := ConRon.Bridge.quotLifted_run hok hr hden hrun1
  cases h2 : callW p n "quot_pin_of" [r1.headD 0, UInt64.ofNat k.slot] m1 with
  | none => rw [h2] at hW; simp [quotPinHitW.k_quot_pin_of] at hW
  | some x2 =>
  obtain ⟨r2, m2⟩ := x2
  rw [h2] at hW; simp only [quotPinHitW.k_quot_pin_of] at hW
  obtain ⟨ci, a2, hrun2, hT2, hg2, hci⟩ := quotPinOf_sim hP hQ n (r1.headD 0) k hT1 hs1.ok r2 m2 h2
  have hbe : (r1.headD 0 != 0) = b1 := by
    cases b1 <;> simp_all
  rw [hbe] at hrun2
  obtain ⟨hs2, -⟩ := ConRon.Bridge.quotPinOf_run hs1.ok hrun2
  cases h3 : callW p n "quot_pin_hit_at" [r2.headD 0, q] m2 with
  | none => rw [h3] at hW; simp [quotPinHitW.k_quot_pin_hit_at] at hW
  | some x3 =>
  obtain ⟨r3, m3⟩ := x3
  rw [h3] at hW; simp only [quotPinHitW.k_quot_pin_hit_at, Option.some.injEq, Prod.mk.injEq] at hW
  obtain ⟨b3, a3, hrun3, hT3, hg3, hb3⟩ := quotPinHitAt_sim hP n hT2 hs2.ok hci
    (ArrExt.decCV (hg1.trans hg2).erecGrow.ext hq)
    (ConRon.Bridge.denoteCV_ext hden (hs1.ext.trans hs2.ext)) r3 m3 h3
  obtain ⟨rfl, rfl⟩ := hW
  refine ⟨b3, a3, ?_, hT3, hg1.trans (hg2.trans hg3), by simpa using hb3⟩
  simp only [ConRon.Arena.quotPinHit, StateT.run_bind, hrun1, L.Arena.except_ok_bind, hrun2, hrun3]

/-- **`quot_stored_lifted(vis)` refines `quotStoredLifted fe`**: the stored `Quot` (`pin_at(46)`,
`env_find`), the lifted pin (`rom_quot_lifted(0)`) at its names (`erec_alloc`, `cv_at_lps`) and the
comparison (`cv_eq`). The stored record's names denote by the environment's invariant. -/
theorem quotStoredLifted_sim {p : Prog} (hP : QuotAtProg p) (hQ : QuotPinSim p dn) (n : Nat)
    {m : Mem} {a : AState} {env : ConLeche.Env} (hT : StageT dn vis fe m a)
    (hok : ConRon.Bridge.StateOK a) (hie : ConRon.Bridge.IFEnvOK env fe a) :
    Sim (callW p n "quot_stored_lifted" [vis] m) (ConRon.Arena.quotStoredLifted fe) a
      (fun r b m' a' => StageT dn vis fe m' a' ∧ IWGrow m m' ∧ (r.headD 0 ≠ 0 ↔ b = true)) := by
  intro r m' h
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (quotStoredLifted_specW p hP.qsl n _ vis) h
  cases n with
  | zero => simp [quotStoredLiftedW] at hW
  | succ n =>
  simp only [quotStoredLiftedW] at hW
  -- `pin_at(46)`, `env_find`
  cases h1 : callW p n "pin_at" [46] m with
  | none => rw [h1] at hW; simp [quotStoredLiftedW.k_pin_at] at hW
  | some x1 =>
  obtain ⟨r1, m1⟩ := x1
  rw [h1] at hW; simp only [quotStoredLiftedW.k_pin_at] at hW
  obtain ⟨e1, rfl, hl, hrunP⟩ := pinAtW_ok (callW_pinAtW hP.pa h1) hT.stage.check.pins.toPinsR
  subst m1
  simp only [List.headD_cons] at hW
  have hpq : (pinQuot).run a = .ok (decI (pinW m (1 + (46 : Word).toNat)), a) := by
    simpa [pinQuot, show PIN_QUOT = (46 : Word).toNat from rfl] using hrunP
  cases h2 : callW p n "env_find" [pinW m (1 + (46 : Word).toNat), vis] m with
  | none => rw [h2] at hW; simp [quotStoredLiftedW.k_env_find] at hW
  | some x2 =>
  obtain ⟨r2, m2⟩ := x2
  rw [h2] at hW; simp only [quotStoredLiftedW.k_env_find] at hW
  obtain ⟨e2, rfl⟩ := envFind_callB hP.basis hl hT.stage.check.env h2
  subst m2
  generalize hw : pinW m (1 + (46 : Word).toNat) = w at hl hpq hW
  by_cases h0 : (findRes m vis w).headD 0 = 0
  · rw [ite_eq_left h0] at hW
    simp only [Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, hm⟩ := hW
    rw [← hm]
    have hmiss := findRes_miss hT.stage.check.env hl h0
    refine ⟨false, a, ?_, hT, IWGrow.refl m, by simp⟩
    simp only [ConRon.Arena.quotStoredLifted, StateT.run_bind, hpq, L.Arena.except_ok_bind, hmiss]
    rfl
  rw [ite_eq_right h0] at hW
  obtain ⟨hfind, ci, hci⟩ := findRes_hit hT.stage.check.env hl h0
  generalize hR : (findRes m vis w).tail.headD 0 = rec at hW hfind hci
  rw [hci] at hfind
  obtain ⟨_nm, _cc, _hn, hdci, _hf⟩ := hie.hit _ ci hfind
  have hdcv := ConRon.Bridge.denoteCI_toConstantVal hdci
  -- `rom_quot_lifted(0)`
  cases h3 : callW p n "rom_quot_lifted" [0] m with
  | none => rw [h3] at hW; simp [quotStoredLiftedW.k_rom_quot_lifted] at hW
  | some x3 =>
  obtain ⟨r3, m3⟩ := x3
  rw [h3] at hW; simp only [quotStoredLiftedW.k_rom_quot_lifted] at hW
  obtain ⟨cl, a1, hrun1, hT1, hg1, hcl⟩ := hQ.ql n vis fe m a 0 (by decide) hT hok r3 m3 h3
  have hrun1' : (ConRon.Arena.internCI (ConLeche.quotAOf true)).run a = .ok (cl, a1) := hrun1
  obtain ⟨hs1, -⟩ := ConRon.Bridge.internCI_fresh hok hrun1'
  -- `erec_alloc(CV.size)`
  cases h4 : callW p n "erec_alloc" [CV.size] m3 with
  | none => rw [h4] at hW; simp [quotStoredLiftedW.k_erec_alloc] at hW
  | some x4 =>
  obtain ⟨r4, m4⟩ := x4
  rw [h4] at hW; simp only [quotStoredLiftedW.k_erec_alloc] at hW
  have hA := callW_erecAlloc hP.erAlloc h4
  obtain ⟨hT4, hg4, hoff4, htop4, hq41⟩ := erAlloc_stageT hA hT1
  obtain ⟨-, hf4, -⟩ := erAllocW_spec hA hT1.stage.iw
  have hqf4 := callW_quotFrame hP.quot (by decide) h4
  have hrd4 := fun x => erRd_congr (m := m3) (m' := m4) (hf4.arr _ (by simp) (by decide))
    (hf4.arr _ (by simp) (by decide)) x
  simp only [hrd4] at hW
  have hcvS : decCV (erecP m) (rec.toNat + CI.cv.toNat) = some ci.toConstantVal := decCI_cv hci
  have hcvS3 := ArrExt.decCV hg1.erecGrow.ext hcvS
  obtain ⟨-, -, hsl3, -, -, -⟩ := decCV_rd_ci (erRdOK m3) hcvS3
  -- `cv_at_lps(a, p + CI.cv, EREC⦃rec + CI.cv + CV.lpsOff⦄, EREC⦃rec + CI.cv + CV.lpsLen⦄)`
  cases h5 : callW p n "cv_at_lps" [r4.headD 0, r3.headD 0 + CI.cv,
      erRd m3 (rec + (CI.cv + CV.lpsOff)), erRd m3 (rec + (CI.cv + CV.lpsLen))] m4 with
  | none => rw [h5] at hW; simp [quotStoredLiftedW.k_cv_at_lps] at hW
  | some x5 =>
  obtain ⟨r5, m5⟩ := x5
  rw [h5] at hW; simp only [quotStoredLiftedW.k_cv_at_lps] at hW
  obtain ⟨cv', a2, hrun2, hT5, hg5, -, hdec5, -, -, -, -⟩ := cvAtLps_sim hP n hT1.stage hT4 hs1.ok
    hqf4 hg4 (d := r4.headD 0) (c := r3.headD 0) (by rw [hoff4]; exact Nat.le_refl _)
    (by rw [htop4, hoff4]; simp) hq41 (ArrExt.decCV hg4.erecGrow.ext (decCI_cv hcl)) hsl3
    (ConRon.Bridge.denoteNListE_ext hs1.ext _ _ (ConRon.Bridge.denoteCV_inv hdcv).2.1) r5 m5 h5
  -- `cv_eq(rec + CI.cv, a)`
  cases h6 : callW p n "cv_eq" [rec + CI.cv, r4.headD 0] m5 with
  | none => rw [h6] at hW; simp [quotStoredLiftedW.k_cv_eq] at hW
  | some x6 =>
  obtain ⟨r6, m6⟩ := x6
  obtain ⟨s6, rfl, -, hm6, hr6⟩ := triple_of_callW (s₀ := ⟨m5, Locals.init []⟩)
    (cvEq_spec' p hP.canon n _ (rec + CI.cv) (r4.headD 0)) h6
  rw [h6] at hW; simp only [quotStoredLiftedW.k_cv_eq, Option.some.injEq, Prod.mk.injEq] at hW
  obtain ⟨rfl, e⟩ := hW
  have e2 : s'.mem = m5 := by
    first | exact e.symm.trans hm6 | exact e.trans hm6 | exact (hm6.symm.trans e).symm | exact hm6.symm.trans e
  have hcvS5 := ArrExt.decCV hg5.erecGrow.ext hcvS3
  have hrc : (rec + CI.cv).toNat = rec.toNat + CI.cv.toNat := by
    obtain ⟨w, hw, -⟩ := decCV_name hcvS5
    exact off_add_toNat rfl (L.Arena.erecP_lt64 hw)
  have hb := cvEqB_ok (erRdOK m5) (by rw [hrc]; exact hcvS5) hdec5
  refine ⟨ci.toConstantVal == cv', a2, ?_, ?_, ?_, ?_⟩
  · simp only [ConRon.Arena.quotStoredLifted, StateT.run_bind, hpq, L.Arena.except_ok_bind, hfind,
      hrun1', hrun2, StateT.run_pure]
    rfl
  · rw [e2]; exact hT5
  · rw [e2]; exact hg1.trans hg5
  · simp only [List.headD_cons, hr6, hb, beq_iff_eq]
    by_cases hcc : ci.toConstantVal = cv' <;> simp [hcc]

/-- **`quot_form_ok(vis, k, q)` refines `quotFormOk fe k cv`**: at `Quot.sound` the stored `Quot`'s
form (`quot_stored_lifted`) against the record's (`quot_lifted(4, q)`); every other slot passes. -/
theorem quotFormOk_sim {p : Prog} (hP : QuotAtProg p) (hQ : QuotPinSim p dn) (n : Nat) {m : Mem}
    {a : AState} {q : Word} {cv : IConstantVal} {c : ConLeche.ConstantVal} {env : ConLeche.Env}
    (k : ConLeche.QuotKind) (hT : StageT dn vis fe m a) (hck : ConRon.Bridge.CheckOK ConAgua.lim env fe a)
    (hr : ConRon.Bridge.ReadOK a) (hq : decCV (erecP m) q.toNat = some cv)
    (hden : ConRon.Arena.Frontend.denoteCV a.store cv = some c) :
    Sim (callW p n "quot_form_ok" [vis, UInt64.ofNat k.slot, q] m) (ConRon.Arena.quotFormOk fe k cv) a
      (fun r b m' a' => StageT dn vis fe m' a' ∧ IWGrow m m' ∧ (r.headD 0 ≠ 0 ↔ b = true)) := by
  intro r m' h
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (quotFormOk_specW p hP.qfo n _ vis (UInt64.ofNat k.slot) q) h
  cases n with
  | zero => simp [quotFormOkW] at hW
  | succ n =>
  simp only [quotFormOkW] at hW
  cases k with
  | sound =>
    rw [ite_eq_left (by decide)] at hW
    cases h1 : callW p n "quot_stored_lifted" [vis] m with
    | none => rw [h1] at hW; simp [quotFormOkW.k_quot_stored_lifted] at hW
    | some x1 =>
    obtain ⟨r1, m1⟩ := x1
    rw [h1] at hW; simp only [quotFormOkW.k_quot_stored_lifted] at hW
    obtain ⟨b1, a1, hrun1, hT1, hg1, hb1⟩ :=
      quotStoredLifted_sim hP hQ n hT hck.state hck.ienv r1 m1 h1
    obtain ⟨hs1, -⟩ := ConRon.Bridge.quotStoredLifted_run hck.state hr hck.pins hck.ienv hrun1
    cases h2 : callW p n "quot_lifted" [4, q] m1 with
    | none => rw [h2] at hW; simp [quotFormOkW.k_quot_lifted] at hW
    | some x2 =>
    obtain ⟨r2, m2⟩ := x2
    rw [h2] at hW; simp only [quotFormOkW.k_quot_lifted] at hW
    obtain ⟨b2, a2, hrun2, hT2, hg2, hb2⟩ := quotLifted_sim hP hQ n .sound hT1 hs1.ok
      (ArrExt.decCV hg1.erecGrow.ext hq) (ConRon.Bridge.denoteCV_ext hden hs1.ext) r2 m2 h2
    refine ⟨b1 == b2, a2, ?_, ?_, ?_, ?_⟩
    · simp only [ConRon.Arena.quotFormOk, StateT.run_bind, hrun1, L.Arena.except_ok_bind, hrun2,
        StateT.run_pure]
      rfl
    all_goals
      by_cases e1 : r1.headD 0 = 0 <;> by_cases e2 : r2.headD 0 = 0 <;>
        simp only [e1, e2, ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
          Option.some.injEq, Prod.mk.injEq] at hW <;>
        obtain ⟨rfl, rfl⟩ := hW
    all_goals first
      | exact hT2
      | exact hg1.trans hg2
      | (cases b1 <;> cases b2 <;> simp_all)
  | type | ctor | lift | ind =>
    rw [ite_eq_right (by decide)] at hW
    simp only [Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, hm⟩ := hW
    rw [← hm]
    exact ⟨true, a, rfl, hT, IWGrow.refl m, by simp⟩

end qph

/-! ## `quot_at(k, q)` and the two simulations `check_quot_record` takes -/

/-- **A pin at a stream's names** (`ci_at_lps(c, po, pl)` refines `ci.atLps ps`) under `StageT`:
the fresh record after it. Open: its six kinds (`cv_at_lps` by `cvAtLps_sim`, a definition's
value by `inst_lp`, a recursor's rules by `rules_at_lps_go`/`fire_levels_at`). -/
structure CiAtLpsSim (p : Prog) (dn : NIdx → Option ConLeche.Name) : Prop where
  ci : ∀ (n : Nat) (vis : Word) (fe : IFEnv) (m : Mem) (a : AState) (c po pl : Word)
    (ci : IConstantInfo) (ps : List NIdx) (psv : List ConLeche.Name) (cc : ConLeche.ConstantInfo),
    StageT dn vis fe m a → ConRon.Bridge.StateOK a → ConRon.Bridge.ReadOK a →
    decCI (erecP m) c.toNat = some ci → ConRon.Arena.Frontend.denoteCI a.store ci = some cc →
    hslice? (erecP m) po.toNat pl.toNat = some ps →
    ConRon.Arena.Frontend.denoteNList a.store.ns ps = some psv →
    Sim (callW p n "ci_at_lps" [c, po, pl] m) (ci.atLps ps) a
      (fun r ci' m' a' => StageT dn vis fe m' a' ∧ IWGrow m m' ∧
        decCI (erecP m') (r.headD 0).toNat = some ci')

section qat
variable {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv}

/-- **`quot_at(k, q)` refines `quotAt k cv`**: the form `cv` declares, its pin, then the pin at
`cv`'s names. -/
theorem quotAt_sim {p : Prog} (hP : QuotAtProg p) (hQ : QuotPinSim p dn) (hC : CiAtLpsSim p dn)
    (n : Nat) {m : Mem} {a : AState} {q : Word} {cv : IConstantVal} {c : ConLeche.ConstantVal}
    (k : ConLeche.QuotKind) (hT : StageT dn vis fe m a) (hok : ConRon.Bridge.StateOK a)
    (hr : ConRon.Bridge.ReadOK a) (hq : decCV (erecP m) q.toNat = some cv)
    (hden : ConRon.Arena.Frontend.denoteCV a.store cv = some c) :
    Sim (callW p n "quot_at" [UInt64.ofNat k.slot, q] m) (ConRon.Arena.quotAt k cv) a
      (fun r ci m' a' => StageT dn vis fe m' a' ∧ IWGrow m m' ∧
        decCI (erecP m') (r.headD 0).toNat = some ci) := by
  intro r m' h
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (quotAt_specW p hP.qat n _ (UInt64.ofNat k.slot) q) h
  cases n with
  | zero => simp [quotAtW] at hW
  | succ n =>
  simp only [quotAtW] at hW
  cases h1 : callW p n "quot_lifted" [UInt64.ofNat k.slot, q] m with
  | none => rw [h1] at hW; simp [quotAtW.k_quot_lifted] at hW
  | some x1 =>
  obtain ⟨r1, m1⟩ := x1
  rw [h1] at hW; simp only [quotAtW.k_quot_lifted] at hW
  obtain ⟨b1, a1, hrun1, hT1, hg1, hb1⟩ := quotLifted_sim hP hQ n k hT hok hq hden r1 m1 h1
  obtain ⟨hs1, -⟩ := ConRon.Bridge.quotLifted_run hok hr hden hrun1
  cases h2 : callW p n "quot_pin_of" [r1.headD 0, UInt64.ofNat k.slot] m1 with
  | none => rw [h2] at hW; simp [quotAtW.k_quot_pin_of] at hW
  | some x2 =>
  obtain ⟨r2, m2⟩ := x2
  rw [h2] at hW; simp only [quotAtW.k_quot_pin_of] at hW
  obtain ⟨ci, a2, hrun2, hT2, hg2, hci⟩ := quotPinOf_sim hP hQ n (r1.headD 0) k hT1 hs1.ok r2 m2 h2
  have hbe : (r1.headD 0 != 0) = b1 := by
    cases b1 <;> simp_all
  rw [hbe] at hrun2
  obtain ⟨hs2, hpin⟩ := ConRon.Bridge.quotPinOf_run hs1.ok hrun2
  have hq2 : decCV (erecP m2) q.toNat = some cv := ArrExt.decCV (hg1.trans hg2).erecGrow.ext hq
  obtain ⟨-, -, hsl2, -, -⟩ := decCV_rd (erRdOK m2) hq2
  simp only [L.Ind.erRd_foldN] at hW
  cases h3 : callW p n "ci_at_lps" [r2.headD 0, erRd m2 (q + CV.lpsOff), erRd m2 (q + CV.lpsLen)] m2 with
  | none => rw [h3] at hW; simp [quotAtW.k_ci_at_lps] at hW
  | some x3 =>
  obtain ⟨r3, m3⟩ := x3
  rw [h3] at hW; simp only [quotAtW.k_ci_at_lps, Option.some.injEq, Prod.mk.injEq] at hW
  obtain ⟨ci', a3, hrun3, hT3, hg3, hdec3⟩ := hC.ci n vis fe m2 a2 _ _ _ ci cv.levelParams
    c.levelParams _ hT2 hs2.ok (ConRon.Bridge.RStep.of_istep hs2 hs1.read).read hci hpin hsl2
    (ConRon.Bridge.denoteNListE_ext (hs1.ext.trans hs2.ext) _ _ (ConRon.Bridge.denoteCV_inv hden).2.1)
    r3 m3 h3
  obtain ⟨rfl, rfl⟩ := hW
  refine ⟨ci', a3, ?_, hT3, hg1.trans (hg2.trans hg3), hdec3⟩
  simp only [ConRon.Arena.quotAt, StateT.run_bind, hrun1, L.Arena.except_ok_bind, hrun2, hrun3]

/-- **The simulations `check_quot_record` takes**, from the slot reader's and `ci_at_lps`'s. -/
theorem quotSims_of {p : Prog} (hP : QuotAtProg p) (hQ : QuotPinSim p dn) (hC : CiAtLpsSim p dn) :
    QuotSims p dn :=
  ⟨fun n _ _ _ _ _ _ _ k hT hok hr hq hden => quotPinHit_sim hP hQ n k hT hok hr hq hden,
   fun n _ _ _ _ _ _ _ k hT hok hr hq hden => quotAt_sim hP hQ hC n k hT hok hr hq hden,
   fun n _ _ _ _ _ _ _ k _ hT hck hr hq hden => quotFormOk_sim hP hQ n k hT hck hr hq hden⟩

end qat

end L.Ind
