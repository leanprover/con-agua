module

public import ConAgua.Arena.RecGenSpec.ClassFeR
public import ConAgua.Arena.GrindAttr
public import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import ConAgua.Checker.NoVerdictTree
public import ConAgua.Checker.NoVerdictFns
import ConAgua.Arena.RecClassSpec.CrW
import ConAgua.Arena.RecClassSpec.PiBWRoom
import ConAgua.Arena.IndSumSpec.ConsSumCtors
public import ConAgua.Arena.IndSumSpec.ConsBlockRecsTF
import all ConAgua.Arena.IndInstall
import ConAgua.Arena.RecClassSpec.MjProg
public import ConAgua.L.ErrSpec
import ConAgua.L.WordOff
import ConAgua.Arena.Verdict

@[expose] public section

/-!
# `cons_block_recs_temp`: the generated family pushed in place (lane `ronsync2`, stage 3)

`cons_block_recs_temp(infos.off, infos.len, vis, prevs.off, prevs.len)` (`IndInstall.lean`) is
con-ron's `consBlockRecsTemp`: each record pushed (`env_push`), the row it displaced (`env_row_get`,
a `rec3` record) appended (`sl_snoc`). The refinement (`cbrt_ok`) gives what
`gen_rec_check_pop_all` takes (`genRecCheckPopAll_refines`): the displaced rows as a stable slice of
`decPrev`/`decPrevC` records and `PopOK` (template: `RecGenSpec/ClassFeR`'s `ferW_ok`).
`cons_block_recs_bare_temp` (con-ron's `consBlockRecsBareTemp`, the generated family without its
rules) is the same walk over the `rec4` records, each `.recInfo` record built by `rec_info_rec`
(`cbrbt_ok`).
-/

noncomputable section

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena

/-- The lookups of `cons_block_recs_temp`. -/
structure CbrtLook (p : Prog) : Prop where
  cbrt : p.lookup "cons_block_recs_temp" = some consBlockRecsTemp

set_option experimental.vcgen true in
/-- **`cons_block_recs_temp`'s unified model**: the callees lifted. -/
l_model cbrtE_spec (p : Prog) (hP : CbrtLook p)
  fns [hP.cbrt ↦ cbrtE]
  specs [callW_spec p n "env_row_get", callW_spec p n "rec3", callW_spec p n "env_push",
    callW_spec p n "sl_snoc"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, ld64_rdW_specT, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE] unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-! ## The appended displaced rows -/

theorem FA2.append' {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β} {as' : List α} {bs' : List β},
      FA2 R as bs → FA2 R as' bs' → FA2 R (as ++ as') (bs ++ bs')
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons h1 h2, h => .cons h1 (FA2.append' h2 h)

/-- `sl_snoc` of a stably decoding pointer onto a stable slice. -/
theorem SPL.snoc {α : Type} {dec : Mem → Nat → Option α} {vis : Word} {fe : IFEnv} {a : AState}
    {n : Nat} {m m' : Mem} {o l x : Word} {r : List Word} {xs : List α} {y : α}
    (h : snocW n m o l x = some (r, m')) (hS : StageR vis fe m a) (hl : SPL dec m o.toNat l.toNat xs)
    (hy : StabD (fun m => dec m x.toNat) m y) :
    StageR vis fe m' a ∧ IWGrow m m' ∧ MemFrame [IW] [200] m m' ∧
      SPL dec m' (r.headD 0).toNat (r.tail.headD 0).toNat (xs ++ [y]) := by
  obtain ⟨hb, ps, hps, hf⟩ := hl
  obtain ⟨hr, hd, hg, hfr, -, ht⟩ := snocW_decN h hS.iw.iwSize hS.iw.ctl hb hps
  have hroom := snocW_room h hS.iw.iwSize hS.iw.ctl hb hps
  subst hr
  refine ⟨⟨CheckR.frame_iw hfr hS.check, IWOK.of_iw hfr hS.iw hroom⟩, hg, hfr, by simp only [List.headD_cons, List.tail_cons]; omega,
    ps ++ [x.toNat], by simpa using hd, FA2.append' (FA2.imp (fun _ _ hq => hq.grow hg) hf) (.cons (hy.grow hg) .nil)⟩

/-! ## `cons_block_recs_temp` under the stage relation -/

/-- **`cons_block_recs_temp` is `consBlockRecsTemp`**: from a stage at `vis`, the records a slice of
`EREC` pointers below the top, and the displaced rows so far (`prevs`, their counters `cs`) a
stable slice popping as a stack; the result's view the pushed environment's, the displaced rows
appended (`decPrev`, `decPrevC`), still a stack. -/
theorem cbrt_ok {p : Prog} (hEF : EnvFlagsProg p) (hrg : p.lookup "env_row_get" = some envRowGetL)
    (hia : p.lookup "iw_alloc" = some iwAlloc) (hr3 : p.lookup "rec3" = some rec3)
    (hcp : p.lookup "iw_copy" = some iwCopy) (hsn : p.lookup "sl_snoc" = some slSnoc) :
    ∀ (n : Nat) (m m' : Mem) (a : AState) (vis : Word) (fe : IFEnv) (io il po pl : Word)
      (infos : List IConstantInfo) (prevs : List (NIdx × Option IConstantInfo))
      (cs : List (NIdx × Word)) (r : List Word),
    cbrtE p n m io il vis po pl = .ok (r, m') → StageR vis fe m a →
    decPL m (decCI (erecP m)) io.toNat il.toNat = some infos → io.toNat + il.toNat ≤ iwTop m →
    SPL decPrev m po.toNat pl.toNat prevs → SPL decPrevC m po.toNat pl.toNat cs →
    PopOK (ownC m) vis cs.reverse →
    StageR (r.headD 0) (ConRon.Arena.consBlockRecsTemp infos fe prevs).1 m' a ∧ IWGrow m m' ∧
      SPL decPrev m' (r.tail.headD 0).toNat (r.tail.tail.headD 0).toNat
        (ConRon.Arena.consBlockRecsTemp infos fe prevs).2 ∧
      ∃ cs', SPL decPrevC m' (r.tail.headD 0).toNat (r.tail.tail.headD 0).toNat cs' ∧
        PopOK (ownC m') (r.headD 0) cs'.reverse := by
  intro n
  induction n with
  | zero => intro m m' a vis fe io il po pl infos prevs cs r h; rw [cbrtE.eq_1] at h; cases h
  | succ n ih =>
  intro m m' a vis fe io il po pl infos prevs cs r h hS hd hb hsp hspc hPop
  have hsz := hS.iw.iwSize
  by_cases hz : il = 0
  · rw [cbrtE.arm1 _ _ _ _ _ _ _ _ hz] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    have : infos = [] := by
      have := decPL_length _ hd; rw [hz] at this; exact List.eq_nil_of_length_eq_zero (by simpa using this)
    subst this
    exact ⟨by simpa [ConRon.Arena.consBlockRecsTemp] using hS, IWGrow.refl m,
      by simpa [ConRon.Arena.consBlockRecsTemp] using hsp, cs, by simpa using hspc, by simpa using hPop⟩
  have hl0 : il.toNat ≠ 0 := fun e => hz (UInt64.toNat_inj.mp (by simpa using e))
  obtain ⟨j, hj⟩ : ∃ j, il.toNat = j + 1 := ⟨il.toNat - 1, by omega⟩
  obtain ⟨cq, ci, infos', rfl, hcq, hci, hrest⟩ := decPL_cons (by rw [← hj]; exact hd)
  obtain ⟨e0, t0⟩ := rec2RdN (w := io) (k := 0) (by simpa using hcq) hsz
  simp only [show UInt64.ofNat 0 = (0 : Word) from rfl, UInt64.add_zero] at e0
  obtain ⟨w, hw, hw32, hwnm⟩ := decCI_name hci
  have ew : rdW (m.arr64 (tierA EREC ((UInt64.ofNat cq + (CI.cv + CV.name) : Word) >>> 40)))
      ((UInt64.ofNat cq + (CI.cv + CV.name) : Word) &&& 1099511627775) = w :=
    (erRdOK m).at _ CI.cv_name_toNat (by rw [t0]; exact hw)
  rw [cbrtE.arm2 _ _ _ _ _ _ _ _ hz, e0, ew] at h
  -- `env_row_get`
  rcases h1 : callW p n "env_row_get" [w] m with _ | ⟨r1, m1⟩
  · rw [h1, liftE_none, cbrtE.k_env_row_get.none] at h; cases h
  rw [h1, liftE_some, cbrtE.k_env_row_get.arm1] at h
  obtain ⟨s1, hs1, hm1, -, hr1⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (envRowGet_spec p hrg n ⟨m, Locals.init []⟩ w) h1
  have em1 : m1 = m := hs1 ▸ hm1
  subst hr1
  rw [em1] at h
  simp only [List.headD_cons, List.tail_cons] at h
  -- `rec3`
  rcases h2 : callW p n "rec3" [w, (ownRaw m w).1, (ownRaw m w).2] m with _ | ⟨r2, m2⟩
  · rw [h2, liftE_none, cbrtE.k_rec3.none] at h; cases h
  rw [h2, liftE_some, cbrtE.k_rec3.arm1] at h
  obtain ⟨s2, hs2, -, h2'⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (rec3_specW p hia n hr3 ⟨m, Locals.init []⟩ _ _ _) h2
  subst hs2
  obtain ⟨hS2, hg2, hre, hget2, htop2⟩ := recW_stage h2' hS rfl
  have hO2 : ownC s2.mem = ownC m := ownC_iw (recW_post h2' hS.iw.ctl hS.iw.iwSize rfl).2.2.2.1
  -- `env_push`
  rcases h3 : callW p n "env_push" [vis, UInt64.ofNat cq] s2.mem with _ | ⟨r3, m3⟩
  · rw [h3, liftE_none, cbrtE.k_env_push.none] at h; cases h
  rw [h3, liftE_some, cbrtE.k_env_push.arm1] at h
  have hci2 : decCI (erecP s2.mem) (UInt64.ofNat cq : Word).toNat = some ci := by
    rw [t0]; exact (IWGrow.ext hg2).decCI hci
  obtain ⟨hS3, hg3⟩ := envPush_stage hEF h3 hS2 hci2
  obtain ⟨hO3, hr3', hv3⟩ := envPush_ownC hEF h3 hS2.check.env hci2
    (show 161 < (s2.mem.arr64 CTL).size by have := hS2.iw.ctl; omega)
  -- the displaced row's records
  have hg02 := hg2
  have hprev := rec3PrevD hS.check.env hw32
  have hent : decPrev s2.mem (r2.headD 0).toNat = some (ci.name, fe.idx[ci.name]?) := by
    rw [hre]
    simp only [List.headD_cons, decPrev, bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
    have g0 := hget2 0 (by simp); have g1 := hget2 1 (by simp); have g2 := hget2 2 (by simp)
    simp only [Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at g0 g1 g2
    refine ⟨decI w, ?_, (ownRaw m w).1, by simpa [iwA, aread_apply] using g1, (ownRaw m w).2,
      by simpa [iwA, aread_apply] using g2, _, rec3PrevD_grow hg02 hprev, by rw [hwnm]⟩
    simp only [iwH, hd?, iwA, aread_apply, g0]; simp [hw32]
  have hroom2 : (r2.headD 0).toNat + 3 ≤ iwTop s2.mem := by
    have := htop2; simp only [List.length_cons, List.length_nil, iwTop] at this
    rw [hre]; simp only [List.headD_cons, iwTop]; omega
  have hentS := rec3DecPrev_stab hent hroom2
  have hentC : StabD (fun m => decPrevC m (r2.headD 0).toNat) s2.mem (ci.name, (ownRaw m w).1) := by
    refine rec3DecPrevC_stab ?_ hroom2
    rw [hre]
    simp only [List.headD_cons, decPrevC, bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
    have g0 := hget2 0 (by simp); have g1 := hget2 1 (by simp)
    simp only [Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at g0 g1
    refine ⟨decI w, ?_, (ownRaw m w).1, by simpa [iwA, aread_apply] using g1, by rw [hwnm]⟩
    simp only [iwH, hd?, iwA, aread_apply, g0]; simp [hw32]
  -- `sl_snoc`
  rcases h4 : callW p n "sl_snoc" [po, pl, r2.headD 0] m3 with _ | ⟨r4, m4⟩
  · rw [h4, liftE_none, cbrtE.k_sl_snoc.none] at h; cases h
  rw [h4, liftE_some, cbrtE.k_sl_snoc.arm1] at h
  obtain ⟨s4, hs4, -, h4'⟩ := triple_of_callW (s₀ := ⟨m3, Locals.init []⟩)
    (slSnoc_specW p hia hcp hsn n ⟨m3, Locals.init []⟩ _ _ _) h4
  subst hs4
  have hg03 := hg2.trans hg3
  obtain ⟨hS4, hg4, hfr4, hsp4⟩ := SPL.snoc h4' hS3 (hsp.grow hg03) (hentS.grow hg3)
  obtain ⟨-, -, -, hspc4⟩ := SPL.snoc h4' hS3 (hspc.grow hg03) (hentC.grow hg3)
  have hO4 : ownC s4.mem = ownC m3 := ownC_iw hfr4
  -- the stack grows by the push
  have hcC : (ownRaw m w).1 = ownC m ci.name := by rw [hwnm]; simp only [ownC, decI_word_self w hw32]
  have hvis1 : (vis + 1).toNat = vis.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  have hE := hS.check.env
  have hcm : (ownRaw m ci.name.word.toUInt64).1 = (ownRaw m w).1 := by rw [hcC]; rfl
  have hO3' : ownC m3 = updC (ownC s2.mem) ci.name (vis + 1) := hO3
  have hPop4 : PopOK (ownC s4.mem) (r3.headD 0) ((cs ++ [(ci.name, (ownRaw m w).1)]).reverse) := by
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, hO4, hO3', hO2, hr3',
      List.headD_cons]
    refine ⟨by simp [updC], fun e => by have := congrArg UInt64.toNat e; rw [hvis1] at this; simp at this,
      ownRaw_fst_lt m w, fun hc0 => ?_, fun hc0 n' hn' => ?_, ?_⟩
    · have := hE.fresh ci.name (by rw [hcm]; exact hc0)
      rw [hcm] at this; rw [hvis1]; omega
    · simp only [updC, ite_eq_right hn']
      intro e
      have hn1 : (ownRaw m n'.word.toUInt64).1 = ownC m n' := rfl
      exact hn' (hE.uniq n' ci.name (by rw [hn1, e]; exact hc0) (by rw [hn1, e, hcm]))
    · rw [updC_idem, hcC, updC_self rfl, show vis + 1 - 1 = vis by simp]
      exact hPop
  -- the rest
  have hio1 := rec2ToNat_succ (o := io) (i := io.toNat) (Nat.le_refl _) (by have : iwTop m < 2 ^ 64 := (rdW (m.arr64 CTL) 200).toNat_lt; omega)
  have hil1 := L.toNat_sub_one_of_ne hz
  have hg04 := hg03.trans hg4
  rcases h5 : cbrtE p n s4.mem (io + 1) (il - 1) (r3.headD 0) (r4.headD 0) (r4.tail.headD 0) with e | ⟨r5, m5⟩
  · rw [h5, cbrtE.k_cons_block_recs_temp.none] at h; cases h
  rw [h5, cbrtE.k_cons_block_recs_temp.arm1] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  have hb' : io.toNat + 1 + j ≤ iwTop m := by omega
  obtain ⟨hS5, hg5, hsp5, cs', hspc5, hPop5⟩ := ih s4.mem m5 a (r3.headD 0) (fe.push ci) (io + 1) (il - 1)
    (r4.headD 0) (r4.tail.headD 0) infos' (prevs ++ [(ci.name, fe.idx[ci.name]?)])
    (cs ++ [(ci.name, (ownRaw m w).1)]) r5 h5 hS4
    (by rw [hio1, hil1, hj]; exact decPL_ci_grow hg04 hb' hrest)
    (by rw [hio1, hil1, hj]; have : iwTop m ≤ iwTop s4.mem := hg04.iw; omega) hsp4 hspc4 hPop4
  simp only [List.headD_cons, List.tail_cons, ConRon.Arena.consBlockRecsTemp]
  exact ⟨hS5, hg04.trans hg5, hsp5, cs', hspc5, hPop5⟩

/-- **`cons_block_recs_temp(io, il, vis, 0, 0)`'s call**: `cbrt_ok` from the empty displaced rows. -/
theorem cbrt_call {p : Prog} (hP : CbrtLook p) (hEF : EnvFlagsProg p) (hrg : p.lookup "env_row_get" = some envRowGetL)
    (hia : p.lookup "iw_alloc" = some iwAlloc) (hr3 : p.lookup "rec3" = some rec3)
    (hcp : p.lookup "iw_copy" = some iwCopy) (hsn : p.lookup "sl_snoc" = some slSnoc)
    {n : Nat} {m m' : Mem} {a : AState} {vis : Word} {fe : IFEnv} {io il : Word} {r : List Word}
    {infos : List IConstantInfo}
    (hc : callW p n "cons_block_recs_temp" [io, il, vis, 0, 0] m = some (r, m'))
    (hS : StageR vis fe m a) (hd : decPL m (decCI (erecP m)) io.toNat il.toNat = some infos)
    (hb : io.toNat + il.toNat ≤ iwTop m) :
    StageR (r.headD 0) (ConRon.Arena.consBlockRecsTemp infos fe []).1 m' a ∧ IWGrow m m' ∧
      SPL decPrev m' (r.tail.headD 0).toNat (r.tail.tail.headD 0).toNat
        (ConRon.Arena.consBlockRecsTemp infos fe []).2 ∧
      ∃ cs, SPL decPrevC m' (r.tail.headD 0).toNat (r.tail.tail.headD 0).toNat cs ∧
        PopOK (ownC m') (r.headD 0) cs.reverse := by
  obtain ⟨s', hs', -, hx⟩ := triple_of_callE (cbrtE_spec p hP n ⟨m, Locals.init []⟩ io il vis 0 0)
    (callE_of_callW hc)
  subst hs'
  exact cbrt_ok hEF hrg hia hr3 hcp hsn n m s'.mem a vis fe io il 0 0 infos [] [] r hx hS hd hb
    (by simpa using SPL.nil (dec := decPrev) (m := m) 0 (Nat.zero_le _))
    (by simpa using SPL.nil (dec := decPrevC) (m := m) 0 (Nat.zero_le _)) trivial


/-! ## `cons_block_recs_bare_temp`: the generated family without its rules -/

/-- The lookups of `cons_block_recs_bare_temp`. -/
structure CbrbtLook (p : Prog) : Prop where
  cbrbt : p.lookup "cons_block_recs_bare_temp" = some consBlockRecsBareTemp

set_option experimental.vcgen true in
/-- **`cons_block_recs_bare_temp`'s unified model**: the callees lifted. -/
l_model cbrbtE_spec (p : Prog) (hP : CbrbtLook p)
  fns [hP.cbrbt ↦ cbrbtE]
  specs [callW_spec p n "env_row_get", callW_spec p n "rec3", callW_spec p n "block_shape_major_idx_at",
    callW_spec p n "block_shape_rule_prefix_at", callW_spec p n "rec_info_rec", callW_spec p n "env_push",
    callW_spec p n "sl_snoc"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, ld64_rdW_specT, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE] unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- `rec_info_rec` keeps the own row counters. -/
theorem ownC_riW {m m' : Mem} {cv mi rp isK reo rel q : Word}
    (h : riW m cv mi rp isK reo rel = some (q, m')) : ownC m' = ownC m := by
  simp only [riW_eq] at h
  split at h; · cases h
  rename_i q1 m1 h1
  split at h; · cases h
  simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
  have hm1 : m1 = erAllocMem m CI.recSize := by
    unfold erAllocW at h1; split at h1 <;> (repeat' split at h1) <;> simp_all
  simp only [recInfoMem, ownC_erecPutMem, hm1]
  unfold erAllocMem; split
  · exact ownC_frame (MemFrame.setCtl m 129 _) (by simp) (by decide)
  · exact ownC_frame (MemFrame.setCtl m 130 _) (by simp) (by decide)

/-- **`cons_block_recs_bare_temp` is `consBlockRecsBareTemp`**: from a stage at `vis`, the shape
decoded, the generated family a slice of `rec4` records, and the displaced rows so far (`prevs`,
their counters `cs`) a stable slice popping as a stack; the result's view the pushed environment's
(each recursor at its record's major index and rule prefix, no K flag, no rule), the displaced rows
appended (`decPrev`, `decPrevC`), still a stack. -/
theorem cbrbt_ok {p : Prog} (hL : CbrLook p) (hpu : p.lookup "erec_put" = some erecPut)
    (hEF : EnvFlagsProg p) (hrg : p.lookup "env_row_get" = some envRowGetL)
    (hia : p.lookup "iw_alloc" = some iwAlloc) (hr3 : p.lookup "rec3" = some rec3)
    (hcp : p.lookup "iw_copy" = some iwCopy) (hsn : p.lookup "sl_snoc" = some slSnoc)
    (pp : Word) (bs : BlockShape) :
    ∀ (n : Nat) (m m' : Mem) (a : AState) (vis : Word) (fe : IFEnv) (mm oo ol po pl : Word)
      (gs : List (IConstantVal × TargetMajor × List EIdx)) (prevs : List (NIdx × Option IConstantInfo))
      (cs : List (NIdx × Word)) (r : List Word),
    cbrbtE p n m pp mm oo ol vis po pl = .ok (r, m') → StageR vis fe m a →
    DecB (fun m => decBS m pp.toNat) m bs → PSlR decRR gs oo ol m → mm.toNat + ol.toNat < 2 ^ 64 →
    SPL decPrev m po.toNat pl.toNat prevs → SPL decPrevC m po.toNat pl.toNat cs →
    PopOK (ownC m) vis cs.reverse →
    StageR (r.headD 0) (ConRon.Arena.consBlockRecsBareTemp bs mm.toNat gs fe prevs).1 m' a ∧
      IWGrow m m' ∧
      SPL decPrev m' (r.tail.headD 0).toNat (r.tail.tail.headD 0).toNat
        (ConRon.Arena.consBlockRecsBareTemp bs mm.toNat gs fe prevs).2 ∧
      ∃ cs', SPL decPrevC m' (r.tail.headD 0).toNat (r.tail.tail.headD 0).toNat cs' ∧
        PopOK (ownC m') (r.headD 0) cs'.reverse := by
  intro n
  induction n with
  | zero => intro m m' a vis fe mm oo ol po pl gs prevs cs r h; rw [cbrbtE.eq_1] at h; cases h
  | succ n ih =>
  intro m m' a vis fe mm oo ol po pl gs prevs cs r h hS hbs hgs hml hsp hspc hPop
  have hsz := hS.iw.iwSize
  by_cases hz : ol = 0
  · rw [cbrbtE.arm1 _ _ _ _ _ _ _ _ _ _ hz] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    have : gs = [] := by
      have := decPL_length _ (hgs.1.get (OMono.decPL decRR_mono _ _)); rw [hz] at this
      exact List.eq_nil_of_length_eq_zero (by simpa using this)
    subst this
    exact ⟨by simpa [ConRon.Arena.consBlockRecsBareTemp] using hS, IWGrow.refl m,
      by simpa [ConRon.Arena.consBlockRecsBareTemp] using hsp, cs, by simpa using hspc, by simpa using hPop⟩
  have hgb := hgs.bound
  have hl0 : ol.toNat ≠ 0 := fun e => hz (UInt64.toNat_inj.mp (by simpa using e))
  obtain ⟨g, gs', rfl, hgd, hgs'⟩ := hgs.uncons hz hsz
  obtain ⟨cvv, TM, rhss⟩ := g
  have hgd0 : decRR (truncM m) (rdW (m.arr64 IW) oo).toNat = some (cvv, TM, rhss) := hgd
  simp only [decRR, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hgd0
  obtain ⟨cvp, hcvp, cv', hcv', mp, hmp, TM', hTM', rh', hrh', he⟩ := hgd0
  have hcveq : cvv = cv' := (congrArg Prod.fst he).symm
  subst hcveq
  obtain ⟨-, hcvpm⟩ := L.Ind.iwN_truncM_some (i := (rdW (m.arr64 IW) oo).toNat + 0) (by simpa using hcvp)
  obtain ⟨e0, t0⟩ := rec2RdN (w := rdW (m.arr64 IW) oo) (k := 0) hcvpm hsz
  simp only [show UInt64.ofNat 0 = (0 : Word) from rfl, UInt64.add_zero] at e0
  have hcvE : decCV (erecP m) (UInt64.ofNat cvp : Word).toNat = some cvv := by
    rw [t0]; exact decCVp_truncM hcv'
  obtain ⟨w, hw, hw32, hwnm⟩ := decCV_name hcvE
  have ew : rdW (m.arr64 (tierA EREC (UInt64.ofNat cvp >>> 40))) (UInt64.ofNat cvp &&& 1099511627775) = w :=
    erRd_of _ _ hw
  rw [cbrbtE.arm2 _ _ _ _ _ _ _ _ _ _ hz, e0, ew] at h
  -- `env_row_get`
  rcases h1 : callW p n "env_row_get" [w] m with _ | ⟨r1, m1⟩
  · rw [h1, liftE_none, cbrbtE.k_env_row_get.none] at h; cases h
  rw [h1, liftE_some, cbrbtE.k_env_row_get.arm1] at h
  obtain ⟨s1, hs1, hm1, -, hr1⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (envRowGet_spec p hrg n ⟨m, Locals.init []⟩ w) h1
  have em1 : m1 = m := hs1 ▸ hm1
  subst hr1
  rw [em1] at h
  simp only [List.headD_cons, List.tail_cons] at h
  -- `rec3`
  rcases h2 : callW p n "rec3" [w, (ownRaw m w).1, (ownRaw m w).2] m with _ | ⟨r2, m2⟩
  · rw [h2, liftE_none, cbrbtE.k_rec3.none] at h; cases h
  rw [h2, liftE_some, cbrbtE.k_rec3.arm1] at h
  obtain ⟨s2, hs2, -, h2'⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (rec3_specW p hia n hr3 ⟨m, Locals.init []⟩ _ _ _) h2
  subst hs2
  obtain ⟨hS2, hg2, hre, hget2, htop2⟩ := recW_stage h2' hS rfl
  have hO2 : ownC s2.mem = ownC m := ownC_iw (recW_post h2' hS.iw.ctl hS.iw.iwSize rfl).2.2.2.1
  -- the major index and the rule prefix
  rcases h3 : callW p n "block_shape_major_idx_at" [pp, mm] s2.mem with _ | ⟨r3, m3⟩
  · rw [h3, liftE_none, cbrbtE.k_block_shape_major_idx_at.none] at h; cases h
  rw [h3, liftE_some, cbrbtE.k_block_shape_major_idx_at.arm1] at h
  obtain ⟨s3, hs3, -, hm3, hr3⟩ := triple_of_callW (s₀ := ⟨s2.mem, Locals.init []⟩)
    (mj_spec p hL.mi n ⟨s2.mem, Locals.init []⟩ pp mm) h3
  have em3 : m3 = s2.mem := hs3 ▸ hm3
  subst em3
  rcases h4 : callW p n "block_shape_rule_prefix_at" [pp, mm] s2.mem with _ | ⟨r4, m4⟩
  · rw [h4, liftE_none, cbrbtE.k_block_shape_rule_prefix_at.none] at h; cases h
  rw [h4, liftE_some, cbrbtE.k_block_shape_rule_prefix_at.arm1] at h
  obtain ⟨s4, hs4, -, hm4, hr4⟩ := triple_of_callW (s₀ := ⟨s2.mem, Locals.init []⟩)
    (rp_spec p hL.rpa n ⟨s2.mem, Locals.init []⟩ pp mm) h4
  have em4 : m4 = s2.mem := hs4 ▸ hm4
  subst em4
  simp only at hr3 hr4
  rw [hr3, hr4] at h
  obtain ⟨hmj, hrp⟩ := bmjW_rpW_eq (r := mm) (hbs.grow (decBS_mono _) hg2) hS2.iw.iwSize
  -- `rec_info_rec`
  rcases h5 : callW p n "rec_info_rec" [UInt64.ofNat cvp, bmjW s2.mem pp mm, brpW s2.mem pp mm, 0, 0, 0] s2.mem
    with _ | ⟨r5, m5⟩
  · rw [h5, liftE_none, cbrbtE.k_rec_info_rec.none] at h; cases h
  rw [h5, liftE_some, cbrbtE.k_rec_info_rec.arm1] at h
  obtain ⟨s5, hs5, -, h5'⟩ := triple_of_callW (s₀ := ⟨s2.mem, Locals.init []⟩)
    (ri_spec p hL hpu n ⟨s2.mem, Locals.init []⟩ _ _ _ _ _ _) h5
  subst hs5
  obtain ⟨hS5, hg5, hci5⟩ := riRec_stage h5' hS2 ((IWGrow.ext hg2).decCV hcvE)
    (show decRules (erecP s2.mem) (0 : Word).toNat (0 : Word).toNat = some [] by simp [decRules])
  rw [hmj, hrp, show ((0 : Word) != 0) = false from rfl] at hci5
  generalize hci : IConstantInfo.recInfo cvv (bs.majorIdxAt mm.toNat) (bs.rulePrefixAt mm.toNat) false [] = ci
    at hci5
  have hcin : ci.name = cvv.name := by rw [← hci]; rfl
  have hO5 : ownC s5.mem = ownC s2.mem := ownC_riW h5'
  -- `env_push`
  rcases h6 : callW p n "env_push" [vis, r5.headD 0] s5.mem with _ | ⟨r6, m6⟩
  · rw [h6, liftE_none, cbrbtE.k_env_push.none] at h; cases h
  rw [h6, liftE_some, cbrbtE.k_env_push.arm1] at h
  obtain ⟨hS6, hg6⟩ := envPush_stage hEF h6 hS5 hci5
  obtain ⟨hO6, hr6', hv6⟩ := envPush_ownC hEF h6 hS5.check.env hci5
    (show 161 < (s5.mem.arr64 CTL).size by have := hS5.iw.ctl; omega)
  -- the displaced row's records
  have hprev := rec3PrevD hS.check.env hw32
  have hent : decPrev s2.mem (r2.headD 0).toNat = some (ci.name, fe.idx[ci.name]?) := by
    rw [hre]
    simp only [List.headD_cons, decPrev, bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
    have g0 := hget2 0 (by simp); have g1 := hget2 1 (by simp); have g2 := hget2 2 (by simp)
    simp only [Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at g0 g1 g2
    refine ⟨decI w, ?_, (ownRaw m w).1, by simpa [iwA, aread_apply] using g1, (ownRaw m w).2,
      by simpa [iwA, aread_apply] using g2, _, rec3PrevD_grow hg2 hprev, by rw [hcin, hwnm]⟩
    simp only [iwH, hd?, iwA, aread_apply, g0]; simp [hw32]
  have hroom2 : (r2.headD 0).toNat + 3 ≤ iwTop s2.mem := by
    have := htop2; simp only [List.length_cons, List.length_nil, iwTop] at this
    rw [hre]; simp only [List.headD_cons, iwTop]; omega
  have hentS := rec3DecPrev_stab hent hroom2
  have hentC : StabD (fun m => decPrevC m (r2.headD 0).toNat) s2.mem (ci.name, (ownRaw m w).1) := by
    refine rec3DecPrevC_stab ?_ hroom2
    rw [hre]
    simp only [List.headD_cons, decPrevC, bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
    have g0 := hget2 0 (by simp); have g1 := hget2 1 (by simp)
    simp only [Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ] at g0 g1
    refine ⟨decI w, ?_, (ownRaw m w).1, by simpa [iwA, aread_apply] using g1, by rw [hcin, hwnm]⟩
    simp only [iwH, hd?, iwA, aread_apply, g0]; simp [hw32]
  -- `sl_snoc`
  rcases h7 : callW p n "sl_snoc" [po, pl, r2.headD 0] m6 with _ | ⟨r7, m7⟩
  · rw [h7, liftE_none, cbrbtE.k_sl_snoc.none] at h; cases h
  rw [h7, liftE_some, cbrbtE.k_sl_snoc.arm1] at h
  obtain ⟨s7, hs7, -, h7'⟩ := triple_of_callW (s₀ := ⟨m6, Locals.init []⟩)
    (slSnoc_specW p hia hcp hsn n ⟨m6, Locals.init []⟩ _ _ _) h7
  subst hs7
  have hg26 := hg5.trans hg6
  have hg06 := hg2.trans hg26
  obtain ⟨hS7, hg7, hfr7, hsp7⟩ := SPL.snoc h7' hS6 (hsp.grow hg06) (hentS.grow hg26)
  obtain ⟨-, -, -, hspc7⟩ := SPL.snoc h7' hS6 (hspc.grow hg06) (hentC.grow hg26)
  have hO7 : ownC s7.mem = ownC m6 := ownC_iw hfr7
  -- the stack grows by the push
  have hcC : (ownRaw m w).1 = ownC m ci.name := by
    rw [hcin, hwnm]; simp only [ownC, decI_word_self w hw32]
  have hvis1 : (vis + 1).toNat = vis.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  have hE := hS.check.env
  have hcm : (ownRaw m ci.name.word.toUInt64).1 = (ownRaw m w).1 := by rw [hcC]; rfl
  have hPop7 : PopOK (ownC s7.mem) (r6.headD 0) ((cs ++ [(ci.name, (ownRaw m w).1)]).reverse) := by
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, hO7, hO6, hO5, hO2, hr6',
      List.headD_cons]
    refine ⟨by simp [updC], fun e => by have := congrArg UInt64.toNat e; rw [hvis1] at this; simp at this,
      ownRaw_fst_lt m w, fun hc0 => ?_, fun hc0 n' hn' => ?_, ?_⟩
    · have := hE.fresh ci.name (by rw [hcm]; exact hc0)
      rw [hcm] at this; rw [hvis1]; omega
    · simp only [updC, ite_eq_right hn']
      intro e
      have hn1 : (ownRaw m n'.word.toUInt64).1 = ownC m n' := rfl
      exact hn' (hE.uniq n' ci.name (by rw [hn1, e]; exact hc0) (by rw [hn1, e, hcm]))
    · rw [updC_idem, hcC, updC_self rfl, show vis + 1 - 1 = vis by simp]
      exact hPop
  -- the rest
  have hol1 := L.toNat_sub_one_of_ne hz
  have hmm1 : (mm + 1).toNat = mm.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  have hg07 := hg06.trans hg7
  rcases h8 : cbrbtE p n s7.mem pp (mm + 1) (oo + 1) (ol - 1) (r6.headD 0) (r7.headD 0) (r7.tail.headD 0)
    with e | ⟨r8, m8⟩
  · rw [h8, cbrbtE.k_cons_block_recs_bare_temp.none] at h; cases h
  rw [h8, cbrbtE.k_cons_block_recs_bare_temp.arm1] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
  obtain ⟨hS8, hg8, hsp8, cs', hspc8, hPop8⟩ := ih s7.mem m8 a (r6.headD 0) (fe.push ci) (mm + 1) (oo + 1)
    (ol - 1) (r7.headD 0) (r7.tail.headD 0) gs' (prevs ++ [(ci.name, fe.idx[ci.name]?)])
    (cs ++ [(ci.name, (ownRaw m w).1)]) r8 h8 hS7 (hbs.grow (decBS_mono _) hg07)
    (hgs'.grow (fun q => decRR_mono q) hg07) (by rw [hmm1, hol1]; omega) hsp7 hspc7 hPop7
  subst hci
  rw [hmm1] at hS8 hsp8
  simp only [List.headD_cons, List.tail_cons, ConRon.Arena.consBlockRecsBareTemp]
  exact ⟨hS8, hg07.trans hg8, hsp8, cs', hspc8, hPop8⟩

/-- **`cons_block_recs_bare_temp(p, 0, out.off, out.len, vis, 0, 0)`'s call**: `cbrbt_ok` from the
empty displaced rows. -/
theorem cbrbt_call {p : Prog} (hP : CbrbtLook p) (hL : CbrLook p) (hpu : p.lookup "erec_put" = some erecPut)
    (hEF : EnvFlagsProg p) (hrg : p.lookup "env_row_get" = some envRowGetL)
    (hia : p.lookup "iw_alloc" = some iwAlloc) (hr3 : p.lookup "rec3" = some rec3)
    (hcp : p.lookup "iw_copy" = some iwCopy) (hsn : p.lookup "sl_snoc" = some slSnoc)
    {n : Nat} {m m' : Mem} {a : AState} {vis : Word} {fe : IFEnv} {pp oo ol : Word} {r : List Word}
    {bs : BlockShape} {gs : List (IConstantVal × TargetMajor × List EIdx)}
    (hc : callW p n "cons_block_recs_bare_temp" [pp, 0, oo, ol, vis, 0, 0] m = some (r, m'))
    (hS : StageR vis fe m a) (hbs : DecB (fun m => decBS m pp.toNat) m bs) (hgs : PSlR decRR gs oo ol m) :
    StageR (r.headD 0) (ConRon.Arena.consBlockRecsBareTemp bs 0 gs fe []).1 m' a ∧ IWGrow m m' ∧
      SPL decPrev m' (r.tail.headD 0).toNat (r.tail.tail.headD 0).toNat
        (ConRon.Arena.consBlockRecsBareTemp bs 0 gs fe []).2 ∧
      ∃ cs, SPL decPrevC m' (r.tail.headD 0).toNat (r.tail.tail.headD 0).toNat cs ∧
        PopOK (ownC m') (r.headD 0) cs.reverse := by
  obtain ⟨s', hs', -, hx⟩ := triple_of_callE (cbrbtE_spec p hP n ⟨m, Locals.init []⟩ pp 0 oo ol vis 0 0)
    (callE_of_callW hc)
  subst hs'
  exact cbrbt_ok hL hpu hEF hrg hia hr3 hcp hsn pp bs n m s'.mem a vis fe 0 oo ol 0 0 gs [] [] r hx hS hbs hgs
    (by simpa using ol.toNat_lt)
    (by simpa using SPL.nil (dec := decPrev) (m := m) 0 (Nat.zero_le _))
    (by simpa using SPL.nil (dec := decPrevC) (m := m) 0 (Nat.zero_le _)) trivial

end L.Ind

end
