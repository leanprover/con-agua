module

public import ConAgua.Arena.IndInstallSpec.PartsShapeFacts
import ConAgua.Arena.IndPartsSpec.BpcW
import ConAgua.Arena.IndPartsSpec.PartsSliceCopy
import ConAgua.Arena.IndPartsSpec.PlW
import ConAgua.Arena.IndPartsSpec.PartsPSlCons
public import ConAgua.Arena.IndPosSpec.Pos2CvLpsWStage
public import ConAgua.Arena.GrindAttr
public import ConAgua.L.GrindAttr
import ConAgua.Arena.IndInstallSpec.PartsAt
import ConAgua.Arena.IndPartsSpec.BlockRecNamesUnreserved
import ConAgua.Arena.IndPartsSpec.IndPartsProg2
import ConAgua.Arena.IndSumSpec.Row
import all ConAgua.Arena.IndInstall
import ConAgua.L.WordOff
import ConAgua.Arena.IndInstallSpec.DomsW

@[expose] public section

/-!
# NestCtx: `ConRon.Arena.BlockShape.nestCtx`

The refinement theorems `blockShapeNestCtx_refines` and the lemmas only they use.
-/

noncomputable section

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena

set_option maxHeartbeats 3200000 in
theorem nck_spec (p : Prog) (hP : NckProg p) (n : Nat) (s₀ : St) (q fo fl : Word) :
    ⦃fun st => st = s₀⦄ invoke p (exec p (n + 1)) "block_shape_nest_ctx" [q, fo, fl]
    ⦃fun r s' => LocEq s' s₀ ∧ nckW n s₀.mem q fo fl = some (r, s'.mem); ⊤⦄ := by
  rw [invoke_eq _ hP.nctx]
  simp only [callFn, blockShapeNestCtx]
  sym only [lang_grind, arena_grind] =>
    vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs, ld64, st64,
      blockShapeMemberNames_spec p hP.alloc hP.namesCopy hP.names n,
      blockShapeLps_spec2 p hP.alloc hP.erCopy hP.erToIw hP.lps n,
      blockShapeNIdxs_spec p hP.alloc hP.nIdxsCopy hP.nIdxs n,
      plW_spec p hP.alloc hP.copy hP.cons hP.slGet hP.paramFind hP.paramPush hP.internParam hP.plGo hP.pl hP.il n,
      blockShapeFormers_spec p hP.alloc hP.fieldCopy hP.formers n,
      (blockShapeFlags_spec p hP.derived hP.flagsAt hP.bounded n).2.2,
      iwAlloc_specW p hP.alloc n] <;>
    finish (gen := 20) [nckW, nckRec, nctxMem, allocMem, allocW, rdW_eq]


theorem nIdxsW_room {n : Nat} {m m' : Mem} {p : Word} {r : List Word}
    (h : nIdxsW n m p = some (r, m')) (hsz : (m.arr64 IW).size < 2 ^ 64) :
    iwTop m + (rdW (m.arr64 IW) (p + 1)).toNat ≤ (m.arr64 IW).size := by
  obtain ⟨_, _, _, -, hal, -, -⟩ := nIdxsW_inv h
  obtain ⟨hq, -, hr⟩ := allocW_facts hal hsz
  simp only [iwTop]; rw [hq] at hr; exact hr

/-- **`block_shape_lps`, below the tops** (no global bound on the record pool needed). -/
theorem lpsW_ok' {vis : Word} {fe : IFEnv} {a : AState} {n : Nat}
    {m m' : Mem} {q : Word} {r : List Word} {bs : BlockShape} (h : lpsW n m q = some (r, m'))
    (hS : StageR vis fe m a) (hq : DecB (fun m => decBS m q.toNat) m bs) :
    StageR vis fe m' a ∧ IWGrow m m' ∧
      decHL m' (r.headD 0).toNat (r.tail.headD 0).toNat = some bs.lps ∧
      (r.headD 0).toNat + (r.tail.headD 0).toNat ≤ iwTop m' := by
  have hqt : decBS (truncM m) q.toNat = some bs := hq
  obtain ⟨hmem, -, -, -, -, -, hpr⟩ := decBS_some hqt
  have hT : iwTop m < 2 ^ 64 := (rdW (m.arr64 CTL) 200).toNat_lt
  have hq8 : q.toNat + 8 < iwTop m := by
    simp only [iwB, bool?, Option.map_eq_some_iff] at hpr
    obtain ⟨w, hw, -⟩ := hpr
    exact (truncM_iw_get hw).1
  obtain ⟨o, l, ho, hl, hdm, hb⟩ := partsAt decMS_mono hmem
  obtain ⟨how, -, -⟩ := partsIwRd ho rfl
  obtain ⟨hlw, -, -⟩ := partsIwRd hl (show (q + 1).toNat = q.toNat + 1 by rw [UInt64.toNat_add]; simp; omega)
  rw [L.ofNat_toNat] at how hlw
  rcases n with _ | n
  · simp [lpsW] at h
  by_cases hl0 : l = 0
  · rw [lpsW_nil n m q (by rw [hlw, hl0])] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    have : bs.members = [] := by have := decPL_length _ (show decPL _ _ _ _ = _ from hdm); rw [hl0] at this; simpa using this
    refine ⟨hS, IWGrow.refl _, ?_, by simp⟩
    simp [BlockShape.lps, this, decHL, hslice?]
  rw [lpsW_cons n m q (by rw [hlw]; exact hl0)] at h
  have hPS : PSlR decMS bs.members o l m := ⟨hdm, hb.resolve_left hl0⟩
  obtain ⟨pc, ms0, ms', hms, hw0, hpb, hm0, -⟩ := partsPSl_cons hPS hl0
  obtain ⟨⟨cvp, hcvp, hcv⟩, -, -⟩ := decMS_some (show decMS (truncM m) pc = some ms0 from hm0)
  obtain ⟨hcw, hcvb, -⟩ := partsIwRd hcvp (UInt64.toNat_ofNat_of_lt' hpb)
  rw [how, hw0, hcw] at h
  obtain ⟨hS', hg, hd, ht⟩ := partsLpsCopy h hS (show DecB (fun m => decCVp m cvp) m ms0.cvT from hcv) hcvb
  refine ⟨hS', hg, ?_, Nat.le_of_eq ht⟩
  rw [hd]; simp [BlockShape.lps, hms]

/-- The model of `block_shape_nest_ctx` against `BlockShape.nestCtx` (through `param_levels`' stub
`intern_ls_iw`): the shape record decoded below the tops, its members' slice below the top
(`hsrc`), the parameters' free variables a handle slice below the top; the context record decoded
below the tops. -/
theorem nckW_ok (n : Nat) (s₀ s' : St) (a₀ : AState)
    (_dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv) (q fo fl : Word) (bs : BlockShape)
    (fvsP : List EIdx) (hS : StageR vis fe s₀.mem a₀) (hq : DecB (fun m => decBS m q.toNat) s₀.mem bs)
    (hsrc : ∀ o l, iwN s₀.mem q.toNat = some o → iwN s₀.mem (q.toNat + 1) = some l → o + l ≤ iwTop s₀.mem)
    (hf : decHL s₀.mem fo.toNat fl.toNat = some fvsP) (hfb : fo.toNat + fl.toNat ≤ iwTop s₀.mem)
    (r : List Word) (hm : nckW n s₀.mem q fo fl = some (r, s'.mem)) :
    AM.ok (bs.nestCtx fvsP) a₀ ∧
      DecB (fun m => decCtx m (r.headD 0).toNat) s'.mem (AM.res (bs.nestCtx fvsP) a₀) ∧
      StageR vis fe s'.mem (AM.st (bs.nestCtx fvsP) a₀) ∧ IWGrow s₀.mem s'.mem ∧
      CtxIn s'.mem (r.headD 0).toNat (· < iwTop s'.mem) ∧ CtxSl s'.mem (r.headD 0).toNat := by
  have hsz := hS.iw.iwSize
  have hcl := hS.iw.ctl
  have hT : iwTop s₀.mem < 2 ^ 64 := (rdW (s₀.mem.arr64 CTL) 200).toNat_lt
  obtain ⟨hq', hq9, hptr1⟩ := partsShapeFacts hq hsrc
  have hptr0 : ∀ o l j v, iwN s₀.mem q.toNat = some o → iwN s₀.mem (q.toNat + 1) = some l → j < l →
      iwN s₀.mem (o + j) = some v → v < iwTop s₀.mem :=
    fun o l j v h1 h2 h3 h4 => by have := hptr1 o l j v h1 h2 h3 h4; omega
  have hkw := partsShapeK hq' hq9
  have hkb : bs.k < 2 ^ 64 := by
    have : bs.k = (UInt64.ofNat bs.k).toNat := by
      obtain ⟨o, l, -, hl', hg'⟩ := decAt_some (decBS_some hq').1
      have := iwN_rdW hl' (by omega); rw [BlockShape.k, decPL_length _ hg']
      rw [UInt64.toNat_ofNat_of_lt' this.2]
    rw [this]; exact UInt64.toNat_lt _
  unfold nckW at hm
  -- the member names
  rcases h1 : memberNamesW n s₀.mem q with _ | ⟨r1, m1⟩
  · rw [h1] at hm; cases hm
  rw [h1] at hm; simp only at hm
  obtain ⟨hr1, hd1, hg1, hf1, ht1⟩ := memberNamesW_dec h1 hsz hcl hq' (by omega) hsrc hptr0
  have hS1 : StageR vis fe m1 a₀ := stage_frame_iw hS hf1 (by
    have := memberNamesW_room h1 hsz; rw [hkw, UInt64.toNat_ofNat_of_lt' hkb] at this
    simp only [iwTop] at this ht1 ⊢; omega)
  -- the level parameters
  rcases h2 : lpsW n m1 q with _ | ⟨r2, m2⟩
  · rw [h2] at hm; cases hm
  rw [h2] at hm; simp only at hm
  obtain ⟨hS2, hg2, hd2, hb2⟩ := lpsW_ok' h2 hS1 (hq.grow (decBS_mono _) hg1)
  have hg02 := hg1.trans hg2
  -- the index counts
  rcases h3 : nIdxsW n m2 q with _ | ⟨r3, m3⟩
  · rw [h3] at hm; cases hm
  rw [h3] at hm; simp only at hm
  have hqg := hq.grow (decBS_mono _) hg02
  obtain ⟨hq'2, hq92, hptr2⟩ := partsShapeFacts hqg (partsHsrc_grow hg02 hq9 hsrc)
  have hsz2 := hS2.iw.iwSize
  have hcl2 := hS2.iw.ctl
  obtain ⟨hr3, hd3, hg3, hf3, ht3⟩ := nIdxsW_dec h3 hsz2 hcl2 hq'2 (by have := hg02.iw; omega)
    (partsHsrc_grow hg02 hq9 hsrc) hptr2
  have hkw2 := partsShapeK hq'2 hq92
  have hS3 : StageR vis fe m3 a₀ := stage_frame_iw hS2 hf3 (by
    have := nIdxsW_room h3 hsz2; rw [hkw2, UInt64.toNat_ofNat_of_lt' hkb] at this
    simp only [iwTop] at this ht3 ⊢; omega)
  have hg03 := hg02.trans hg3
  -- `param_levels`
  obtain ⟨⟨r4, m4⟩, h4, hm⟩ := of_K hm rfl
  obtain ⟨lv, a4, hrun4, hl4, hle4, hS4, hg4⟩ := plW_sim hS3 (by rw [L.Ind.decHL_grow hg3 hb2]; exact hd2)
    (Nat.le_trans hb2 hg3.iw) r4 m4 h4
  have hg04 := hg03.trans hg4
  -- the formers (`np`, `srt` read before them)
  simp only [nckRec] at hm
  rcases h5f : formersW n m4 q with _ | ⟨r5, m5⟩
  · rw [h5f] at hm; cases hm
  rw [h5f] at hm; simp only at hm
  obtain ⟨hq'4, hq94, hptr4⟩ := partsShapeFacts (hq.grow (decBS_mono _) hg04) (partsHsrc_grow hg04 hq9 hsrc)
  have hsz4 := hS4.iw.iwSize
  have hcl4 := hS4.iw.ctl
  obtain ⟨hr5, hd5, hg5, hf5, ht5, hroom5⟩ := formersW_dec h5f hsz4 hcl4 hq'4 hq94
    (partsHsrc_grow hg04 hq9 hsrc) (fun o l j v h1 h2 h3 h4 => by have := hptr4 o l j v h1 h2 h3 h4; omega)
  have hS5 : StageR vis fe m5 a4 := stage_frame_iw hS4 hf5 hroom5
  -- `boundedProp`
  rcases h5b : bpW n m5 q with _ | bnd
  · rw [h5b] at hm; cases hm
  rw [h5b] at hm; simp only at hm
  have hbnd : bnd = bw bs.boundedProp :=
    bpW_ok ((hq.grow (decBS_mono _) (hg04.trans hg5)).get (decBS_mono _) ▸ rfl) h5b
  -- the record
  have hpr := partsNctx_eq m5 (r1.headD 0) (r1.tail.headD 0) (r2.headD 0) (r2.tail.headD 0)
    (rdW (m4.arr64 IW) (q + 4)) (r3.headD 0) (r3.tail.headD 0) fo fl (rdW (m4.arr64 IW) (q + 6)) (r4.headD 0)
    (r5.headD 0) (r5.tail.headD 0) bnd
  rcases h6 : allocW m5 14 with _ | ⟨qq, m6⟩
  · rw [h6] at hm; cases hm
  rw [h6] at hm hpr
  simp only [Option.some.injEq, Prod.mk.injEq] at hm hpr
  obtain ⟨rfl, hm6⟩ := hm
  rw [hm6] at hpr
  obtain ⟨hS6, hg6', htop6, hget⟩ := partsFreshGet hpr.symm hS5 (by simp)
  have hg6 := hg5.trans hg6'
  obtain ⟨hnpw, hnpb, hsl, hse⟩ := partsShapeWords hg04 hq hq9
  have g : ∀ j (hj : j < 14), iwA (truncM s'.mem) (qq.toNat + j) = some ([r1.headD 0, r1.tail.headD 0,
      r2.headD 0, r2.tail.headD 0, rdW (m4.arr64 IW) (q + 4), r3.headD 0, r3.tail.headD 0, fo, fl,
      rdW (m4.arr64 IW) (q + 6), r4.headD 0, r5.headD 0, r5.tail.headD 0, bnd][j]'(by simpa using hj)) :=
    fun j hj => hget j (by simpa using hj)
  have g0 := g 0 (by omega); have g1 := g 1 (by omega); have g2 := g 2 (by omega); have g3 := g 3 (by omega)
  have g4 := g 4 (by omega); have g5 := g 5 (by omega); have g6 := g 6 (by omega); have g7 := g 7 (by omega)
  have g8 := g 8 (by omega); have g9 := g 9 (by omega); have g10 := g 10 (by omega)
  have g11 := g 11 (by omega); have g12 := g 12 (by omega); have g13 := g 13 (by omega)
  simp only [Nat.add_zero, List.getElem_cons_zero, List.getElem_cons_succ] at g0 g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13
  have hrun : (bs.nestCtx fvsP).run a₀ = .ok (⟨bs.memberNames, bs.lps, bs.nP, bs.nIdxs, fvsP, bs.resSort, bs.formers, lv,
      bs.boundedProp⟩, a4) := by
    simp only [ConRon.Arena.BlockShape.nestCtx, StateT.run_bind, hrun4]; rfl
  obtain ⟨hok, hst, hres⟩ := AM.of_run_ok _ _ _ _ hrun
  subst hr1 hr3 hr5
  simp only [List.length_cons, List.length_nil] at htop6
  have gi : ∀ j (hj : j < 14), iwN s'.mem (qq.toNat + j) = some ([rdW (s₀.mem.arr64 CTL) 200,
      UInt64.ofNat bs.k, r2.headD 0, r2.tail.headD 0, rdW (m4.arr64 IW) (q + 4), rdW (m2.arr64 CTL) 200,
      UInt64.ofNat bs.k, fo, fl, rdW (m4.arr64 IW) (q + 6), r4.headD 0, rdW (m4.arr64 CTL) 200,
      UInt64.ofNat bs.k, bnd][j]'(by simpa using hj)).toNat := by
    intro j hj
    rw [← iwN_truncM (by omega)]
    simp only [iwN, nat?]; rw [g j hj]; simp
  have hT' : iwTop s'.mem < 2 ^ 64 := (rdW (s'.mem.arr64 CTL) 200).toNat_lt
  have hsl4 : CtxSl s'.mem qq.toNat := by
    intro i hi o l ho hl'
    have hg6' := hg04.trans hg6
    rcases hi with rfl | rfl | rfl | rfl
    · rw [gi 0 (by omega)] at ho; rw [gi 1 (by omega)] at hl'
      simp only [Option.some.injEq, List.getElem_cons_zero, List.getElem_cons_succ] at ho hl'
      subst ho hl'
      rw [UInt64.toNat_ofNat_of_lt' hkb]
      have := (hg2.trans (hg3.trans (hg4.trans hg6))).iw; omega
    · rw [gi 2 (by omega)] at ho; rw [gi 3 (by omega)] at hl'
      simp only [Option.some.injEq, List.getElem_cons_zero, List.getElem_cons_succ] at ho hl'
      subst ho hl'
      have := (hg3.trans (hg4.trans hg6)).iw; omega
    · rw [gi 5 (by omega)] at ho; rw [gi 6 (by omega)] at hl'
      simp only [Option.some.injEq, List.getElem_cons_zero, List.getElem_cons_succ] at ho hl'
      subst ho hl'
      rw [UInt64.toNat_ofNat_of_lt' hkb]
      have := (hg4.trans hg6).iw; omega
    · rw [gi 7 (by omega)] at ho; rw [gi 8 (by omega)] at hl'
      simp only [Option.some.injEq, List.getElem_cons_zero, List.getElem_cons_succ] at ho hl'
      subst ho hl'
      have := hg6'.iw; omega
  have hin4 : CtxIn s'.mem qq.toNat (· < iwTop s'.mem) := by
    refine ⟨fun j hj => by omega, fun i hi o l ho hl' j hj => ?_⟩
    rcases hi with hi | hi | hi | hi | rfl
    · have := hsl4 i (Or.inl hi) o l ho hl'; omega
    · have := hsl4 i (Or.inr (Or.inl hi)) o l ho hl'; omega
    · have := hsl4 i (Or.inr (Or.inr (Or.inl hi))) o l ho hl'; omega
    · have := hsl4 i (Or.inr (Or.inr (Or.inr hi))) o l ho hl'; omega
    · rw [gi 11 (by omega)] at ho; rw [gi 12 (by omega)] at hl'
      simp only [Option.some.injEq, List.getElem_cons_zero, List.getElem_cons_succ] at ho hl'
      subst ho hl'
      rw [UInt64.toNat_ofNat_of_lt' hkb] at hj
      have := hg6'.iw; omega
  refine ⟨hok, ?_, by rw [hst]; exact hS6, hg04.trans hg6, hin4, hsl4⟩
  rw [hres]
  simp only [List.headD_cons, List.tail_cons] at g0 g1 g5 g6 g11 g12 ⊢
  have hn1 : DecB (fun m => decHL m (rdW (s₀.mem.arr64 CTL) 200).toNat (UInt64.ofNat bs.k).toNat) s'.mem
      bs.memberNames := by
    rw [UInt64.toNat_ofNat_of_lt' hkb]
    exact (decHL_decB hd1 (Nat.le_of_eq ht1)).grow (OMono.decHL _ _) (hg2.trans (hg3.trans (hg4.trans hg6)))
  have hn2 : DecB (fun m => decHL m (r2.headD 0).toNat (r2.tail.headD 0).toNat) s'.mem bs.lps :=
    (decHL_decB hd2 hb2).grow (OMono.decHL _ _) (hg3.trans (hg4.trans hg6))
  have hn3 : DecB (fun m => decNL m (rdW (m2.arr64 CTL) 200).toNat (UInt64.ofNat bs.k).toNat) s'.mem bs.nIdxs := by
    rw [UInt64.toNat_ofNat_of_lt' hkb]
    exact (decNL_decB hd3 (Nat.le_of_eq ht3)).grow (OMono.decNL _ _) (hg4.trans hg6)
  have hn4 : DecB (fun m => decHL m fo.toNat fl.toNat) s'.mem fvsP :=
    (decHL_decB hf hfb).grow (OMono.decHL _ _) (hg04.trans hg6)
  have hn5 : DecB (fun m => decPL m (decCVp m) (rdW (m4.arr64 CTL) 200).toNat (UInt64.ofNat bs.k).toNat)
      s'.mem bs.formers := by
    rw [UInt64.toNat_ofNat_of_lt' hkb]
    exact (decPLcv_decB hd5 (Nat.le_of_eq ht5)).grow (OMono.decPL (fun q => OMono.decCVp q) _ _) hg6'
  have hl4' : (r4.headD 0).toNat < 2 ^ 32 := hl4
  have hsl' : (rdW (m4.arr64 IW) (q + 6)).toNat < 2 ^ 32 := hsl
  show decCtx (truncM s'.mem) qq.toNat = _
  simp only [decCtx, decAt, iwN, iwH, iwB, nat?, hd?, bool?, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13,
    hbnd, bw_ne_zero, Nat.add_assoc,
    Option.map_some, Option.bind_some, bind, pure, hnpw, UInt64.toNat_ofNat_of_lt' hnpb, hl4', hsl', ite_true]
  simp only [show decHL _ _ _ = _ from hn1, show decHL _ _ _ = _ from hn2, show decNL _ _ _ = _ from hn3,
    show decHL _ _ _ = _ from hn4, show decPL _ _ _ _ = _ from hn5, Option.bind_some, hle4, hse]


/-- **`block_shape_nest_ctx` refines `BlockShape.nestCtx`** (through `param_levels`' stub
`intern_ls_iw`): the shape record decoded below the tops, its members' slice below the top
(`hsrc`), the parameters' free variables a handle slice below the top; the context record decoded
below the tops. -/
@[refines ConRon.Arena.BlockShape.nestCtx]
theorem blockShapeNestCtx_refines (p : Prog) (hP : NckProg p) (n : Nat) (s₀ : St) (a₀ : AState)
    (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv) (q fo fl : Word) (bs : BlockShape)
    (fvsP : List EIdx) (hS : StageR vis fe s₀.mem a₀) (hq : DecB (fun m => decBS m q.toNat) s₀.mem bs)
    (hsrc : ∀ o l, iwN s₀.mem q.toNat = some o → iwN s₀.mem (q.toNat + 1) = some l → o + l ≤ iwTop s₀.mem)
    (hf : decHL s₀.mem fo.toNat fl.toNat = some fvsP) (hfb : fo.toNat + fl.toNat ≤ iwTop s₀.mem) :
    ⦃fun s => s = s₀⦄ invoke p (exec p (n + 1)) "block_shape_nest_ctx" [q, fo, fl]
    ⦃fun r s' => LocEq s' s₀ ∧ AM.ok (bs.nestCtx fvsP) a₀ ∧
      DecB (fun m => decCtx m (r.headD 0).toNat) s'.mem (AM.res (bs.nestCtx fvsP) a₀) ∧
      StageR vis fe s'.mem (AM.st (bs.nestCtx fvsP) a₀) ∧ IWGrow s₀.mem s'.mem ∧
      CtxIn s'.mem (r.headD 0).toNat (· < iwTop s'.mem) ∧ CtxSl s'.mem (r.headD 0).toNat; ⊤⦄ :=
  triple_post (nck_spec p hP n s₀ q fo fl) fun r s' ⟨hl, hm⟩ =>
    ⟨hl, nckW_ok n s₀ s' a₀ dn vis fe q fo fl bs fvsP hS hq hsrc hf hfb r hm⟩

end L.Ind

end
