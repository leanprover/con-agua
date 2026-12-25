module

public import ConAgua.Arena.IndT.Sum3
public import ConAgua.Arena.IndSumSpec.SumProg
public import ConAgua.Arena.GrindAttr
public import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import ConAgua.Checker.NoVerdictTree
import all ConAgua.Arena.IndPos2
import ConRon.Bridge.Inductives.SumInstall
import ConRon.Bridge.Inductives.Positivity
import ConAgua.Arena.IndT.Install1
import ConAgua.Arena.IndT.RecGen27
import ConAgua.Arena.RefWalk
import ConAgua.Arena.IndPosSpec.NestKeyMap
import ConAgua.Arena.IndPosSpec.NcGoW
import ConAgua.Arena.IndPosSpec.Snoc
import ConAgua.Arena.IndPosSpec.FgW
import ConAgua.Arena.IndDecPLB
import ConAgua.L.WordOff
import ConAgua.Arena.IndPartsSpec.BlockRecLpsOk
import ConAgua.Arena.IndPosSpec.CtxFields
import ConAgua.Arena.IndPosSpec.UCtx
public import ConAgua.Arena.IndRealOpf
public import ConAgua.Verdict.PosE

@[expose] public section

/-!
# `nest_frame_sorts` refines `nestFrameSorts`, both outcomes

`nfsE` (`l_model … unified`): `open_pis_at_fvars_f` through its `Option` model,
`check_struct_field_sorts_i` through its run (`callE`; `fsorts_ref`), the recursion. `nfs_ref`:
each walked constructor telescope opened at the frame's depth, its fields' sorts at most the
context's sort (twin side con-ron's `nestFrameSorts_specF`'s proof).
-/

noncomputable section

open ConRon.Arena
open Std.WP
open scoped Lean.Order

set_option experimental.vcgen true

namespace L.Ind

open L.Arena

local notation "V" => ConLeche.CheckMode.verified

/-- **`nest_frame_sorts`' unified model**: `open_pis_at_fvars_f` through its `Option` model,
`check_struct_field_sorts_i` through its run (`callE`), the recursion. -/
l_model nfsE_spec (p : Prog) (hf : p.lookup "nest_frame_sorts" = some nestFrameSortsL) (hOpf : OpfF p)
  fns [hf ↦ nfsE]
  specs [opfF_spec p hOpf n]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, ld64_rdW_specT, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE] unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- What `nest_frame_sorts` gives besides the twin's run (from `m`, `a`): the stage relation, growth,
the abstraction memos, the walk memos, the twin's core step. -/
structure NfsPost (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv) (env : ConLeche.Env)
    (m : Mem) (a : AState) (m' : Mem) (a' : AState) : Prop where
  stage : StageC dn vis fe env m' a'
  grow : IWGrow m m'
  abs : AbsOK m'
  pos : PosMR m'
  core : ConRon.Bridge.CoreStep ConAgua.lim env fe a a'

/-- A `NestCtx` record decoded below the top: its `bound` word (`13`), as L tests it. -/
theorem ctx_bound_rd {m : Mem} {p : Word} {c : NestCtx} (hc : decCtx m p.toNat = some c)
    (hin : CtxIn m p.toNat (· < iwTop m)) (hsz : iwTop m < 2 ^ 64) :
    (p + 13).toNat < iwTop m ∧ (rdW (m.arr64 IW) (p + 13) != 0) = c.bound := by
  simp only [decCtx, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, y, hy, rfl⟩ := hc
  have h13 := hin.1 13 (by omega)
  have e : (p + 13).toNat = p.toNat + 13 := by rw [UInt64.toNat_add]; simp; omega
  refine ⟨by rw [e]; exact h13, ?_⟩
  have := iwB_rdW hy (by omega)
  have e2 : (UInt64.ofNat (p.toNat + 13) : Word) = p + 13 := by
    apply UInt64.toNat_inj.mp
    rw [e, UInt64.toNat_ofNat_of_lt' (by have : p.toNat + 13 < iwTop m := h13; simp only [UInt64.size]; omega)]
  rwa [e2] at this

/-- The first record of a `(kinds, closed)` slice decoded below the tops: its closed form's word,
the rest of the slice. -/
theorem outsB_cons {m : Mem} {oO oL : Word} {outs : List (List NestFieldKind × EIdx)}
    (h : OutsB m oO.toNat oL.toNat outs) (hl : oL ≠ 0) (htop : iwTop m < 2 ^ 64) :
    ∃ o os, outs = o :: os ∧ OutsB m (oO + 1).toNat (oL - 1).toNat os ∧
      HW (rdW (m.arr64 IW) (rdW (m.arr64 IW) oO + 2)) ∧
      decI (rdW (m.arr64 IW) (rdW (m.arr64 IW) oO + 2)) = o.2 := by
  have hsz : ((truncM m).arr64 IW).size < 2 ^ 64 := Nat.lt_of_le_of_lt (iwA_truncM_size_le m) htop
  obtain ⟨v, y, xs', hv, hy, hxs', rfl, -, hvb⟩ := decPL_step hsz h hl
  have hv' : iwN m oO.toNat = some v := by
    simp only [iwN, nat?, Option.map_eq_some_iff] at hv ⊢
    obtain ⟨w, hw, rfl⟩ := hv
    exact ⟨w, (truncM_iw_get hw).2, rfl⟩
  obtain ⟨hrd, -⟩ := iwN_rdw hv'
  simp only [decKE, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hy
  obtain ⟨ks, -, e, he, rfl⟩ := hy
  have he' : (iwH m (v + 2) : Option EIdx) = some e := by
    simp only [iwH, hd?] at he ⊢
    rcases hw : iwA (truncM m) (v + 2) with _ | w
    · rw [hw] at he; simp at he
    · rw [(truncM_iw_get hw).2]; rw [hw] at he; exact he
  have hlt : v + 2 < iwTop m := by
    simp only [iwH, hd?] at he
    rcases hw : iwA (truncM m) (v + 2) with _ | w
    · rw [hw] at he; simp at he
    · exact (truncM_iw_get hw).1
  have h2 : (UInt64.ofNat v : Word).toNat + (2 : Word).toNat = v + 2 := by
    rw [UInt64.toNat_ofNat_of_lt' hvb]; rfl
  obtain ⟨hH, hd⟩ := rd_iwH (m := m) (p := UInt64.ofNat v) (i := 2) (by rw [h2]; exact he') (by omega)
  refine ⟨_, xs', rfl, hxs', ?_, ?_⟩ <;> rw [hrd]
  · exact hH
  · exact hd

section sims
variable {p : Prog} (hq : KnotStageProg p) {dn : NIdx → Option ConLeche.Name} {vis : Word}
  {fe : IFEnv} {env : ConLeche.Env} (henv : ConLeche.EnvWF env)
  (hLC : LvlCacheProg p) (hLT : p.lookup "lv_leq_top" = some lvLeqTop)

include hq henv hLC hLT in
/-- **`nest_frame_sorts` refines `nestFrameSorts`, both outcomes** (twin side con-ron's
`nestFrameSorts_specF`'s proof): per constructor its walked telescope opened at the frame's depth
(`open_pis_at_fvars_f`, an abort of class `0` where the twin's `unwrapOr` fails, and where the depth
plus the field count overflows a word), its fields' sorts (`check_struct_field_sorts_i` through its
run, `fsorts_ref`), the rest by induction. -/
theorem nfs_ref (hP : SumProg p)
    (hPos : ∀ {k : Nat} {vs : List Word} {m m' : Mem} {r : List Word},
      callW p k "check_struct_field_sorts_i" vs m = some (r, m') → PosMR m → PosMR m')
    (srt hi : Word) (hs : HW srt) (n : Nat) (hn : n ≤ 2 ^ 62) :
    ∀ (m : Mem) (a : AState) (cO cL oO oL : Word) (cs : List (IConstantVal × Nat))
      (outs : List (List NestFieldKind × EIdx)) (outsP : List (List ConLeche.NestFieldKind × ConLeche.Expr)),
    StageC dn vis fe env m a → AbsOK m → PosMR m →
    cL.toNat = cs.length → cO.toNat + cs.length ≤ iwTop m → CsAt m cO.toNat cs (· < iwTop m) →
    OutsB m oO.toNat oL.toNat outs → (∃ sP, denoteL a.store.ls (decI srt) = some sP) →
    outs.mapM (ConRon.Bridge.Inductives.dOut a.store) = some outsP →
    (∀ o ∈ outsP, ConLeche.Expr.WScoped hi.toNat o.2) →
    RefE (VerdictCtx p) (nfsE p n m vis srt hi cO cL oO oL)
      (ConRon.Arena.nestFrameSorts V fe (decI srt) hi.toNat cs outs) a
      (fun v _ a' => NfsPost dn vis fe env m a v.2 a') := by
  induction n with
  | zero => intros; rw [nfsE.eq_1]; exact RefE.of_cls0 Err.cls_outOfFuel
  | succ n ih =>
  intro m a cO cL oO oL cs outs outsP hC hA hPm hcl hcb hcs hos hsP houtsP hws
  have hS := hC.stage
  have htop : iwTop m < 2 ^ 64 := Nat.lt_of_le_of_lt hS.iw.iw hS.iw.iwSize
  by_cases h0 : cL = 0 ∨ oL = 0
  · rw [nfsE.arm1 p n m vis srt hi cO cL oO oL h0]
    have hnil : ConRon.Arena.nestFrameSorts V fe (decI srt) hi.toNat cs outs = pure () := by
      rcases h0 with h0 | h0
      · subst h0
        have : cs = [] := List.eq_nil_of_length_eq_zero (by rw [← hcl]; rfl)
        subst this
        simp only [ConRon.Arena.nestFrameSorts]
      · subst h0
        have : outs = [] := by
          have h := hos; simp only [OutsB, DecB] at h
          simpa [decPL] using h.symm
        subst this
        cases cs <;> simp only [ConRon.Arena.nestFrameSorts]
    rw [hnil]
    exact RefE.ret rfl ⟨hC, IWGrow.refl m, hA, hPm, ConRon.Bridge.CoreStep.refl hC.check⟩
  have hcl0 : cL ≠ 0 := fun h => h0 (.inl h)
  have hol0 : oL ≠ 0 := fun h => h0 (.inr h)
  -- the constructor's field count
  obtain ⟨c, cs', rfl⟩ : ∃ c cs', cs = c :: cs' := by
    cases cs with
    | nil => exact absurd (UInt64.toNat_inj.mp (by simpa using hcl)) hcl0
    | cons c cs' => exact ⟨c, cs', rfl⟩
  have hcbN : cO.toNat + 1 + cs'.length ≤ iwTop m := by
    have := hcb; simp only [List.length_cons] at this; omega
  obtain ⟨w, hw, hwlt, hw1lt, q, -, -, hnF⟩ := hcs 0 (by simp)
  simp only [Nat.add_zero, List.getElem_cons_zero] at hw hnF hwlt hw1lt
  have hrw : rdW (m.arr64 IW) cO = w := by simp [rdW, hw]
  have hnFw : (rdW (m.arr64 IW) (w + 1)).toNat = c.2 :=
    rd_iwN (p := w) (i := 1) (by simpa using hnF) (by simp; omega)
  -- the walked telescope
  obtain ⟨o, os', rfl, hos', heH, hed⟩ := outsB_cons hos hol0 htop
  obtain ⟨oP, osP', rfl, hoP, hosP'⟩ := ConRon.Bridge.Inductives.mapM_option_cons_inv houtsP
  obtain ⟨tyN, htyN, rfl⟩ : ∃ tyN, denoteE a.store o.2 = some tyN ∧ oP = (o.1.map ConRon.Bridge.Inductives.kindOf, tyN) := by
    simp only [ConRon.Bridge.Inductives.dOut, Option.map_eq_some_iff] at hoP
    obtain ⟨x, hx, rfl⟩ := hoP
    exact ⟨x, hx, rfl⟩
  have hW : ConLeche.Expr.WScoped hi.toNat tyN := hws _ List.mem_cons_self
  by_cases hov : hi + rdW (m.arr64 IW) (w + 1) < hi
  · rw [nfsE.abort1 p n m vis srt hi cO cL oO oL h0 (by rw [hrw]; exact hov)]; exact RefE.of_cls0 rfl
  rw [nfsE.arm2 p n m vis srt hi cO cL oO oL h0 (by rw [hrw]; exact hov), hrw]
  have hhn : hi.toNat + c.2 < 2 ^ 64 := by
    rw [← hnFw, ← L.toNat_add_of_not_lt hov]; exact UInt64.toNat_lt _
  simp only [ConRon.Arena.nestFrameSorts]
  -- `open_pis_at_fvars_f`
  rcases h1 : opfF m [rdW (m.arr64 IW) (w + 1), rdW (m.arr64 IW) (rdW (m.arr64 IW) oO + 2), hi] with _ | ⟨r1, m1⟩
  · rw [liftE_none, nfsE.k_open_pis_at_fvars_f.none]; exact RefE.of_cls0 (by simp)
  rw [liftE_some]
  obtain ⟨x1, a1, hr1, hS1, hg1, hd1, hA1⟩ := opfF_okRA heH h1 hS hA
  rw [hnFw, hed] at hr1
  refine RefE.bind_right hr1 ?_
  obtain ⟨p1, ho1⟩ := ConRon.Bridge.Inductives.openPisAtFvarsF_run hC.check.state htyN hr1
  have hC1 : StageC dn vis fe env m1 a1 := hC.of_pstep hS1 hA1 p1
  have hPm1 : PosMR m1 := hPm.fr (MFr.ofOpfF h1)
  cases x1 with
  | none =>
    have h0' : r1.headD 0 = 0 := hd1
    rw [nfsE.k_open_pis_at_fvars_f.abort1 _ _ _ _ _ _ _ _ _ _ _ _ h0']; exact RefE.of_cls0 rfl
  | some fb =>
  obtain ⟨fvs, body⟩ := fb
  obtain ⟨xsP, xP, htq, hxs, -⟩ := ConRon.Bridge.Inductives.denoteOpen_some_inv ho1
  obtain ⟨h1', hfv, -⟩ := hd1
  obtain ⟨hfd, hfb⟩ := hfv
  have g1 : r1.getD 1 0 = r1.tail.headD 0 := by rcases r1 with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl
  have g2 : r1.getD (1 + 1) 0 = r1.tail.tail.headD 0 := by
    rcases r1 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rfl
  rw [g1, g2] at hfd hfb
  rw [nfsE.k_open_pis_at_fvars_f.arm1 _ _ _ _ _ _ _ _ _ _ _ _ (by rw [h1']; decide)]
  show RefE _ _ (checkStructFieldSortsI V fe false false (decI srt) hi.toNat fvs [] c.2 >>=
    fun _ => ConRon.Arena.nestFrameSorts V fe (decI srt) hi.toNat cs' os') a1 _
  have hws1 : ∀ (i : Nat), i < c.2 → ∀ (x : ConLeche.Expr), xsP[i]? = some x →
      ConLeche.Expr.WScoped (hi.toNat + i) x.fvarTypeD :=
    fun i _ x hx => ConRon.Bridge.Inductives.openers_typeD_WScoped htq hW i x hx
  obtain ⟨sP, hsP0⟩ := hsP
  have hsP1 := ConRon.Bridge.denoteL_ext hsP0 p1.ext
  -- `check_struct_field_sorts_i` (through its run)
  have hR2 := fsorts_ref hq henv hLC hLT hP.hg hP.hpw hP.hcn n (by omega) m1 a1 0 0 srt hi
    (r1.tail.headD 0) (r1.tail.tail.headD 0) 0 0 (rdW (m.arr64 IW) (w + 1)) m1 fvs [] xsP hC1 hA1
    (IWGrow.refl m1) hfd hfb (by simp [decHL, hslice?]) (by simp) hs ⟨_, hsP1⟩ (by rw [hnFw]; exact hhn) hxs
    (by rw [hnFw]; exact hws1)
  rw [hnFw, show ((0 : Word) != 0) = false from rfl] at hR2
  refine RefE.bindRun (s₀ := ⟨m1, Locals.init []⟩) (fun _ => nfsE.k_check_struct_field_sorts_i.none ..)
    (fsortsE_spec p hP.hcfs hP.ad.ftd hP.hfsb n _ vis 0 0 srt hi _ _ 0 0 _)
    (fun hG => hG.nv) id hR2 fun r2 s2 u a2 hc2 _ hr2 ⟨hC2, hg2, hA2⟩ => ?_
  rw [nfsE.k_check_struct_field_sorts_i.arm1]
  have hPm2 : PosMR s2.mem := hPos (callW_of_callE hc2) hPm1
  generalize s2.mem = m2 at hC2 hg2 hA2 hPm2 ⊢
  obtain ⟨c2, -⟩ := ConRon.Bridge.Inductives.checkStructFieldSortsI_spec fe
    ConRon.Bridge.CoreSpec.of_core henv false false (decI srt) sP hi.toNat fvs [] xsP [] c.2 hws1
    a1 a2 u hC1.check ⟨hsP1, hxs, rfl⟩ hr2
  have c12 := (p1.toCore hC.check).trans c2
  have hg02 := hg1.trans hg2
  -- the rest
  have e1 : (cO + 1).toNat = cO.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  have e2 : (cL - 1).toNat = cs'.length := by
    rw [L.toNat_sub_one_of_ne hcl0, hcl]; simp
  have ih' := ih (by omega) m2 a2 (cO + 1) (cL - 1) (oO + 1) (oL - 1) cs' os' osP' hC2 hA2 hPm2 e2
    (by rw [e1]; exact Nat.le_trans hcbN hg02.iw)
    (by rw [e1]; exact (hcs.tail).grow hcbN hg02)
    (hos'.grow hg02) ⟨_, ConRon.Bridge.denoteL_ext hsP0 c12.ext⟩
    (ConRon.Bridge.Inductives.dOut_ext.list c12.ext _ _ hosP')
    (fun y hy => hws y (List.mem_cons_of_mem _ hy))
  exact RefE.lastE (K := nfsE.k_nest_frame_sorts p) (f := fun v => (0, v.2)) (fun _ => rfl)
    (fun _ => rfl) id ih' fun v _ a3 _ hR3 =>
      ⟨hR3.stage, hg02.trans hR3.grow, hR3.abs, hR3.pos, c12.trans hR3.core⟩

end sims

end L.Ind

end
