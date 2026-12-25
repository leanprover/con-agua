module

public import ConAgua.Arena.DeclAxQuotT
public import ConAgua.Arena.DeclDivGateT
public import ConAgua.Arena.DeclOfListT
import ConAgua.Arena.StubNamesRefine
import ConAgua.Arena.DeclKindEnvOne
import all ConAgua.Arena.StubNames
import ConAgua.Arena.DeclArmT
import ConAgua.Arena.StageC
import ConAgua.Arena.RefWalk
import ConAgua.L.ModelGen
import ConAgua.Checker.NoVerdictTree
import ConAgua.Arena.DeclPins
import ConRon.Bridge.Checker.Arms
import ConRon.Bridge.Checker.Base
import ConRon.Bridge.Checker.NatOpNames
public import ConAgua.Arena.DeclNatGateSpec
import all ConAgua.Arena.DeclArms
import ConAgua.Arena.DeclArmDefn

@[expose] public section

/-!
# The definition arm under `StageT` (lane `loopt3`, helper `loopt3-nat`)

`check_decl_defn`'s unified model and its refinement for both outcomes (`cdf_ref`), from `StageT`:
the constant check and the definition check (`ccv_ref`, `checkDefnVal_ref`), then the four gates
under `StageC` at the pre-insertion index, in the twin's order: the structural-`Nat` gate
(`snp_ref`, `DeclNatGateT.lean`), the byte array operations' (`cbo_ref`, `DeclByteGateT.lean`),
the `Nat.div`-family pin gate (`cdmp_ref`, `DeclDivGateT.lean`) and the `String.ofList`/`Char.ofNat`
gate (its contract `ColgSpec`, `DeclOfListT.lean`), each handing back an index with `fe`'s view
(`gate_step`); the push last. The twin side is con-ron's `checkDeclKind_bridge_defn`: `FoldOK` at
the arm's entry carried across the constant check (`checkConstantVal_bridge_of_fold`), the
definition check (`checkDefnVal_bridge`, which gives the pushed index's `StepOK`, what the gates
read the stored value and guards through) and each gate (`FoldOK.sameView`). The variant records
(`PinSetsR`, carried by the callees' write set `StepIn p defnCallFns`) and their twin denotations
(`PinsDenote`, carried by `Ext`) reach the pin gate and the `String.ofList` gate.
-/

open ConRon.Arena
open ConLeche (IndWF CtorWF)
open Std.WP
open scoped Lean.Order


noncomputable section

namespace L.Arena

open L.Ind
open L.Rom (PinSetsR)
open L.Front (DECL DLP DeclsF)
open ConRon.Bridge (CheckOK StepOK FoldOK CoreSpec PinsDenote)

local notation "V" => ConLeche.CheckMode.verified

/-- `check_defn_val` is one of the loop's functions. -/
theorem checkDefnVal_loop : "check_defn_val" ∈ loopFns := loop_mem _ rfl

/-- The definition arm's callees up to the `String.ofList` gate (their frames keep `PinSetsR`). -/
def defnCallFns : List FnName :=
  ["check_constant_val", "check_defn_val", "nat_op_names", "sl_contains",
    "check_structural_nat_pin", "check_byte_op", "nat_div_mod_names", "check_div_mod_pin"]

/-- The definition arm's program facts under `StageT`: its text, the constant and value checks',
the structural and byte array gates' (`ByteGateProg`, which extends `SnpProg`), the byte array
operations' name test, the pin gate's (`CdmpProg`). -/
structure DefnProgT (p : Prog) : Prop where
  df : p.lookup "check_decl_defn" = some checkDeclDefn
  ccv : CcvProg p
  bo : ByteGateProg p
  boh : p.lookup "byte_op_has" = some L.Stubs.byteOpHas
  dm : CdmpProg p
  /-- the arm's callees keep the memory outside a step's write set (the pin variants' header) -/
  step : StepIn p defnCallFns

set_option experimental.vcgen true in
/-- **The model of `check_decl_defn`, both outcomes**: `erec_ci` and the leaves through their runs,
the constant and value checks and the four gates through `callE` (read by their unified models'
specs in `cdf_ref`). -/
l_model checkDeclDefn_specE (p : Prog) (hX : DefnProgT p)
  fns [hX.df ↦ checkDeclDefnE]
  specs [erecCi_specW p hX.ccv.val.rcp n, callW_spec p n "nat_op_names",
    callW_spec p n "sl_contains", callW_spec p n "byte_op_has", callW_spec p n "nat_div_mod_names",
    callW_spec p n "rom_pin_sets", callW_spec p n "env_push"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, ld64_rdW_specT, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  heartbeats 400000 unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- `StageT` across a leaf call that leaves the twin state alone (the stage relation after it given). -/
theorem StageT.of_leaf {p : Prog} (hcl : LeafClosed p) {f : FnName} (hf : f ∈ leafFns) {k : Nat}
    {args : List Word} {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv} {m m' : Mem}
    {a : AState} {r : List Word} (hc : callW p k f args m = some (r, m'))
    (hT : StageT dn vis fe m a) (hS : StageR vis fe m' a) : StageT dn vis fe m' a := by
  have hfr := callW_leafFrame hcl hf hc
  exact ⟨hS, hT.twin.frame hfr leafA_memo leafC_memo leafA_walk leafC_walk leafA_lp leafC_lp leafA_hb leafC_hb,
    by simp only [pinW, hfr.arr PINS leafA_pins (by decide)]; exact hT.flag⟩

/-- **`byte_op_has(x)` refines `byteOpNames`**, read as `contains`: the memory and the twin's
state unchanged (`bohW_iff`, `byteOpNames_run`). -/
theorem byteOpHas_sim {p : Prog} (hbo : p.lookup "byte_op_has" = some L.Stubs.byteOpHas)
    (hpin : p.lookup "pin_at" = some pinAtL) (n : Nat) {vis : Word} {fe : IFEnv} {m : Mem}
    {a : AState} {w : Word} (hS : StageR vis fe m a) (hw : HW w) :
    Sim (callW p n "byte_op_has" [w] m) byteOpNames a
      (fun r bs m' a' => m' = m ∧ a' = a ∧ (r.headD 0 ≠ 0 ↔ bs.contains (decI w) = true)) := by
  intro r m' hc
  cases n with
  | zero => simp [callW_zero] at hc
  | succ k =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (L.Stubs.boh_spec p hbo hpin (k + 1) _ w) hc
  simp only at hW
  obtain ⟨hm, -, hiff⟩ := L.Stubs.bohW_iff hW
  have h0 : pinW m 0 ≠ 0 := fun h0 => by
    rw [L.Stubs.bohW.arm1, L.Stubs.pinAtW_none h0, L.Stubs.bohW.k_pin_at.none] at hW; cases hW
  have hF := hS.check.pins.full h0
  refine ⟨_, a, L.Stubs.byteOpNames_run hF, hm.symm, rfl, ?_⟩
  rw [hiff, contains_map_decI_iff (k := .name) (L.Stubs.boWords_lt hF) hw]

/-- **Past a gate** (its post `SnpPost`): the twin's step from the arm's index `fe0` and the
gate's index answering as `fe0`. -/
theorem gate_step {dn : NIdx → Option ConLeche.Name} {vis : Word} {env : ConLeche.Env}
    {m m' : Mem} {r : Word} {fe0 fe fe' : IFEnv} {a0 a a' : AState}
    (hs : ConRon.Bridge.CoreStep ConAgua.lim env fe0 a0 a) (hsv : ConRon.Bridge.IFEnv.SameView fe fe0)
    (hfl : ConRon.Bridge.FlagsOK fe0) (hQ : SnpPost dn vis fe env m m' r fe' a a') :
    ConRon.Bridge.CoreStep ConAgua.lim env fe0 a0 a' ∧ ConRon.Bridge.IFEnv.SameView fe' fe0 := by
  have hsv' := sameView_trans hQ.same hsv
  exact ⟨⟨hQ.stage.check.congr_find (fun k => (hsv'.find k).symm) hsv'.tbls.symm hsv'.base.symm hfl,
    hs.ext.trans hQ.ext, by rw [hQ.pins, hs.pins]⟩, hsv'⟩

/-- **The definition arm refines `checkDeclKind`, both outcomes**, under `StageT` (con-ron's
`checkDeclKind_bridge_defn`'s decomposition): the record into `EREC` (`erec_ci(i, 1)`), the
constant check with a certified operation's name allowed (`ccv_ref`, `allow = 1`), the definition
check (`checkDefnVal_ref`), then at the pre-insertion index under `StageC` the structural-`Nat`
gate (`snp_ref`) for a `natOpNames` member, the byte array gate (`cbo_ref`) for a `byteOpNames`
member, the pin gate (`cdmp_ref`) over the ROM's variants for a `natDivModNames` member and the
`String.ofList`/`Char.ofNat` gate (`ColgSpec`) at every definition, each handing back an index with
`fe`'s view; the push last. -/
theorem cdf_ref {p : Prog} (hX : DefnProgT p) (hq : KnotStageProg p) (hcl : LeafClosed p)
    (hap : ApdF p) (hkp : CrKeep p) (hcrf : L.Ind.CrfF p) {dn : NIdx → Option ConLeche.Name}
    (hC : CcvSims p dn) (hOL : ColgSpec p dn) {vis : Word} {fe : IFEnv} {env : ConLeche.Env}
    {a : AState} {n : Nat} (hn : n ≤ 2 ^ 62) {m : Mem} {i : Word} {ds : Array IDeclaration} {pins : List INatOpPinSet}
    {pinsP : List ConLeche.NatOpPinSet} {cv : IConstantVal} {v : EIdx}
    {hh : ConLeche.ReducibilityHint} {c : ConLeche.ConstantVal} {x : ConLeche.Expr}
    (hS : StageT dn vis fe m a) (hPS : PinSetsR m pins)
    (hD : DeclsF (m.arr64 DECL) (m.arr64 DLP) ds) (hi : i.toNat < ds.size)
    (hd : ds[i.toNat] = .defnDecl cv v hh) (hfold : FoldOK ConAgua.lim env fe a)
    (hcvd : Frontend.denoteCV a.store cv = some c) (hvd : denoteE a.store v = some x)
    (hPD : PinsDenote a.store pins pinsP) (hCr : L.Stubs.CrOK m) :
    RefE (VerdictCtxU p) (checkDeclDefnE p n m i vis) (checkDeclKind V pins fe (.defnDecl cv v hh)) a
      (fun w fe' a' => CdaPost dn m w.1 w.2 fe' a') := by
  have hfr : ∀ {k : Nat} {f : FnName} {args : List Word} {mx my : Mem} {rx : List Word},
      f ∈ defnCallFns → callW p k f args mx = some (rx, my) → MemFrame stepA stepC mx my := by
    intro k f args mx my rx hf hc
    obtain ⟨s', hs', hfr', -⟩ := triple_of_callW (s₀ := ⟨mx, Locals.init []⟩)
      (hX.step.memFrame k hf args ⟨mx, Locals.init []⟩) hc
    rw [← hs']; exact hfr'
  have hSn := hX.bo.toSnpProg
  have hG := hSn.toNatSubProg'.toNatSubProg.toNatEqProg.toNatTyProg.toNatGuardProg.toNatLitProg.toNatCvProg.toNatGateProg
  cases n with
  | zero => rw [checkDeclDefnE.eq_1]; exact RefE.of_cls0 (by simp)
  | succ n =>
  have hn' : n ≤ 2 ^ 62 := by omega
  rw [checkDeclDefnE.eq_2]
  unfold checkDeclKind
  simp only []
  -- `erec_ci(i, 1)`
  refine RefE.onlySim (fun _ => checkDeclDefnE.k_erec_ci.none ..) (fun _ _ h => h) fun r1 m1 h1 => ?_
  rw [checkDeclDefnE.k_erec_ci.arm1]
  have hf1 := erecCiW_frame h1
  have hCr1 := CrOK.frame hCr hf1 (by decide) (by decide)
  obtain ⟨hT1, hg1, hci1, hcv1, hv1, -⟩ :=
    erecCiW_okT (ci := .defnInfo cv v hh) h1 hS hD hi (by rw [hd]; rfl)
  have hPS1 := L.Arena.PinSetsR.grow hPS (IWGrow.recGrow hg1) (hf1.ctl _ (by decide)) (hf1.ctl _ (by decide))
  rw [hd] at hcv1 hv1
  simp only [stepCV, stepVal] at hcv1 hv1
  generalize r1.headD 0 = q at hci1 hcv1 hv1 ⊢
  obtain ⟨wt, hwt, -, -⟩ := (decCV_words hcv1).2.2
  have hq1 : (q + CI.cv).toNat = q.toNat + CI.cv.toNat :=
    off_add_toNat rfl (by have := erecP_lt64 hwt; omega)
  have hcv1' : decCV (erecP m1) (q + CI.cv).toNat = some cv := by rw [hq1]; exact hcv1
  obtain ⟨wn, hwn, hwnl, hname⟩ := decCV_name hcv1
  have ewn : rdW (m1.arr64 (L.tierA EREC ((q + (CI.cv + CV.name)) >>> 40)))
      (q + (CI.cv + CV.name) &&& 1099511627775) = wn :=
    (erRdOK m1).at _ CI.cv_name_toNat hwn
  rw [ewn]
  -- the constant check, a certified operation's name allowed
  have hcc := ccv_ref hX.ccv hq hap hkp hcrf hC hn' hT1 hcv1'
    hcvd hCr1 (allow := 1) (allowRd := 0) (allowSorry := 0)
  rw [show ((1 : Word) != 0) = true from rfl] at hcc
  refine RefE.bindRun (s₀ := ⟨m1, Locals.init []⟩)
    (fun _ => checkDeclDefnE.k_check_constant_val.none ..)
    (checkConstantVal_specE p hX.ccv n _ vis (q + CI.cv) 1 0 0) (fun hG => hG.nv) id hcc
    fun r3 s3 _ a3 h3 _ hrun3 hP3 => ?_
  rw [checkDeclDefnE.k_check_constant_val.arm1]
  dsimp only at hP3
  have h3w := callW_of_callE h3
  have hPS3 := L.Arena.PinSetsR.step hPS1 hP3.grow (hfr (by decide) h3w)
  obtain ⟨hstep1, hcF⟩ :=
    ConRon.Bridge.checkConstantVal_bridge_of_fold ConRon.Bridge.CoreSpec.of_core hfold hcvd hrun3
  have hok1 := hfold.ofCore hstep1
  have hg3 := hP3.grow
  have hcA := ConRon.Bridge.denoteCV_ext hcvd hstep1.ext
  have hv3 := ConRon.Bridge.denote_ext hvd hstep1.ext
  obtain ⟨wv, hwv, hwvl, rfl⟩ := hd?_some hv1
  -- the definition check
  refine RefE.bindRun (s₀ := ⟨s3.mem, Locals.init []⟩)
    (fun _ => checkDeclDefnE.k_check_defn_val.none ..)
    (checkDefnVal_specE p hX.ccv.val n _ vis q) (fun _ => trivial) id
    (checkDefnVal_ref hX.ccv hq hap hkp hcrf hn' hP3.stage (ArrExt.decCV (L.Ind.IWGrow.ext hg3) hcv1)
      (hg3.ext _ _ hwv) hwvl ⟨_, hcA⟩ hP3.crOK)
    fun r4 s4 ci4 a4 h4 _ hrun4 ⟨hP4, hr4, hci4⟩ => ?_
  rw [checkDeclDefnE.k_check_defn_val.arm1]
  dsimp only at hr4 hP4
  subst hci4
  rw [hr4]
  have h4w := callW_of_callE h4
  have hPS4 := L.Arena.PinSetsR.step hPS3 hP4.grow (hfr (by decide) h4w)
  obtain ⟨hstep2, -, hciD, hcw2, hsh2, -⟩ := ConRon.Bridge.checkDefnVal_bridge
    ConRon.Bridge.CoreSpec.of_core hok1 hcA (ConRon.Bridge.checkConstantVal_typeWF hcF) hv3 hrun4
  have hok4 := hok1.ofCore hstep2
  have hnm4 : denoteN a4.store.ns (decI wn) = some c.name := by
    rw [← hname]
    exact ConRon.Bridge.denoteN_ext (ConRon.Bridge.denoteCV_inv hcA).1 hstep2.ext
  have hPD4 := ConRon.Bridge.PinsDenote.mono (hstep1.ext.trans hstep2.ext) _ _ hPD
  have hci4 : decCI (erecP s4.mem) q.toNat = some (.defnInfo cv (decI wv) hh) :=
    ArrExt.decCI (L.Ind.IWGrow.ext ((hg3.trans hP4.grow))) hci1
  have hCr4 := hP4.crOK
  have hgr4 : IWGrow m s4.mem := hg1.trans (hg3.trans hP4.grow)
  have hcin : (IConstantInfo.defnInfo cv (decI wv) hh).name = decI wn := hname
  rw [hname]
  generalize (IConstantInfo.defnInfo cv (decI wv) hh) = ci at hci4 hciD hcin ⊢
  have hT4 := hP4.stage
  have hfl := hok4.check.ienv.flags
  have pushOK : ∀ (fe' : IFEnv) (a' : AState), FoldOK ConAgua.lim env fe' a' → Ext a4.store a'.store →
      StepOK _ (fe'.push ci) a' := fun fe' a' h hx =>
    h.toStepOK.push h.check.state (ConRon.Bridge.denoteCI_ext hciD hx) hsh2 hcw2
      (hr := ConLeche.RuleWF.of_not_rec (fun _ _ _ _ _ heq => nomatch heq))
  -- the push
  have final : ∀ (fe4 : IFEnv) (m8 : Mem) (a8 : AState), StageC dn vis fe4 env m8 a8 →
      decCI (erecP m8) q.toNat = some ci → IWGrow m m8 →
      RefE (VerdictCtxU p) (checkDeclDefnE.k_env_push p (liftE (callW p n "env_push" [vis, q] m8)))
        (pure (fe4.push ci)) a8 (fun w fe' a' => CdaPost dn m w.1 w.2 fe' a') := by
    intro fe4 m8 a8 hC8 hci8 hg8
    refine RefE.onlySim (fun _ => checkDeclDefnE.k_env_push.none ..) (fun _ _ h => h)
      fun r9 m9 h9 => ?_
    rw [checkDeclDefnE.k_env_push.arm1]
    obtain ⟨hS9, hg9⟩ := push_call hX.ccv.val.rcp h9 hC8.stage hci8
    exact RefE.ret rfl ⟨hS9, leaf_memos hcl (leaf_mem _ rfl) h9 hC8.mem.memos, hg8.trans hg9⟩
  -- (4) the `String.ofList`/`Char.ofNat` gate, at every definition
  have tailO : ∀ (fe6 : IFEnv) (m6 : Mem) (a6 : AState), StageC dn vis fe6 env m6 a6 →
      ConRon.Bridge.IFEnv.SameView fe6 fe → ConRon.Bridge.CoreStep ConAgua.lim env fe a4 a6 →
      decCI (erecP m6) q.toNat = some ci → IWGrow m m6 → PinSetsR m6 pins → L.Stubs.CrOK m6 →
      RefE (VerdictCtxU p) (checkDeclDefnE.j3 p n q wn vis m6)
        (do
          let y ← checkOfListGate V pins fe6 ci (decI wn)
          pure (y.push ci)) a6 (fun w fe' a' => CdaPost dn m w.1 w.2 fe' a') := by
    intro fe6 m6 a6 hC6 hsv6 hstep6 hci6 hg6 hPS6 hCr6
    have hok6 : FoldOK ConAgua.lim env fe6 a6 := (hok4.ofCore hstep6).sameView hsv6
    rw [checkDeclDefnE.j3.arm1]
    refine RefE.bindE (fun _ => checkDeclDefnE.k_check_of_list_gate.none ..) id
      (hOL n hn' hwnl hC6 hok6.envWF hci6 hcin (pushOK fe6 a6 hok6 hstep6.ext)
        (ConRon.Bridge.denoteN_ext hnm4 hstep6.ext) hPS6
        (ConRon.Bridge.PinsDenote.mono hstep6.ext _ _ hPD4) hCr6)
      fun ⟨r7, m7⟩ fe7 a7 _ hQ7 => ?_
    rw [checkDeclDefnE.k_check_of_list_gate.arm1]
    dsimp only at hQ7
    rw [hQ7.ret]
    exact final fe7 m7 a7 hQ7.stage (ArrExt.decCI (L.Ind.IWGrow.ext hQ7.grow) hci6)
      (hg6.trans hQ7.grow)
  -- (3) the `Nat.div`-family pin gate
  have tailD : ∀ (fe5 : IFEnv) (m5 : Mem) (a5 : AState), StageC dn vis fe5 env m5 a5 →
      ConRon.Bridge.IFEnv.SameView fe5 fe → ConRon.Bridge.CoreStep ConAgua.lim env fe a4 a5 →
      decCI (erecP m5) q.toNat = some ci → IWGrow m m5 → PinSetsR m5 pins → L.Stubs.CrOK m5 →
      RefE (VerdictCtxU p) (checkDeclDefnE.j2 p n q wn vis m5)
        (do
          let d ← natDivModNames
          if d.contains (decI wn) = true then do
            let y ← checkDivModPin V pins fe5 ci (decI wn)
            let y ← checkOfListGate V pins y ci (decI wn)
            pure (y.push ci)
          else do
            let y ← pure fe5
            let y ← checkOfListGate V pins y ci (decI wn)
            pure (y.push ci)) a5 (fun w fe' a' => CdaPost dn m w.1 w.2 fe' a') := by
    intro fe5 m5 a5 hC5 hsv5 hstep5 hci5 hg5 hPS5 hCr5
    have hok5 : FoldOK ConAgua.lim env fe5 a5 := (hok4.ofCore hstep5).sameView hsv5
    rw [checkDeclDefnE.j2.arm1]
    refine RefE.bindSim (fun _ => checkDeclDefnE.k_nat_div_mod_names.none ..)
      (natDivModNames_ref hG n m5 a5 · · hC5.stage ·) fun r6 ns m6 a6 h6 hrun6 ⟨hS6, hg6, hd6⟩ => ?_
    obtain ⟨rfl, -⟩ := ConRon.Bridge.natDivModNames_run hok5.check.pins hrun6
    rw [checkDeclDefnE.k_nat_div_mod_names.arm1]
    have hC6 := StageC.of_frame hC5 hS6 hC5.check (callW_leafFrame hcl (leaf_mem _ (by decide)) h6)
      (Ext.refl _)
    have hPS6 := L.Arena.PinSetsR.step hPS5 hg6 (hfr (by decide) h6)
    have hCr6 := hkp.call (im_mem _ rfl) h6 hCr5
    obtain ⟨hdl6, -⟩ := decRL0 hd6
    refine RefE.onlySim (fun _ => checkDeclDefnE.k_sl_contains_2.none ..)
      (Q := fun r m' => callW p n "sl_contains" [r6.headD 0, r6.tail.headD 0, wn] m6 = some (r, m'))
      (fun _ _ h => h) fun r7 m7 h7 => ?_
    obtain ⟨b7, a7, hrun7, hS7, hg7, hb7, -⟩ :=
      slContains_ref hG.lSlContains _ _ wn ns hwnl n m6 a6 r7 m7 ⟨hS6, hdl6⟩ h7
    obtain ⟨rfl, rfl⟩ : ns.contains (decI wn) = b7 ∧ a6 = a7 := by
      simpa [StateT.run, pure, StateT.pure, Except.pure] using hrun7
    have hC7 := StageC.of_frame hC6 hS7 hC6.check (callW_leafFrame hcl (leaf_mem _ (by decide)) h7)
      (Ext.refl _)
    have hPS7 := L.Arena.PinSetsR.step hPS6 hg7 (hfr (by decide) h7)
    have hCr7 := hkp.call (im_mem _ rfl) h7 hCr6
    have hg57 : IWGrow m5 m7 := hg6.trans hg7
    have hci7 := ArrExt.decCI (L.Ind.IWGrow.ext hg57) hci5
    by_cases hb : r7.headD 0 = 0
    · have hno : ns.contains (decI wn) = false := by rw [← hb7, hb]; rfl
      rw [checkDeclDefnE.k_sl_contains_2.arm2 _ _ _ _ _ _ _ hb, hno]
      simp only [Bool.false_eq_true, ite_false, pure_bind]
      exact tailO fe5 m7 a6 hC7 hsv5 hstep5 hci7 (hg5.trans hg57) hPS7 hCr7
    have hyes : ns.contains (decI wn) = true := by
      rw [← hb7]; exact bne_iff_ne.mpr hb
    rw [checkDeclDefnE.k_sl_contains_2.arm1 _ _ _ _ _ _ _ hb, hyes]
    simp only [ite_true]
    refine RefE.onlySim (fun _ => checkDeclDefnE.k_rom_pin_sets.none ..)
      (Q := fun r m' => callW p n "rom_pin_sets" [] m7 = some (r, m')) (fun _ _ h => h)
      fun r0 m0 h0 => ?_
    rw [checkDeclDefnE.k_rom_pin_sets.arm1]
    obtain ⟨hS0, hg0, hPS0, hI0⟩ := romPinSets_ref hX.dm.toDmProg10 hC7.stage hPS7 h0
    have hC0 := StageC.of_frame hC7 hS0 hC7.check (callW_leafFrame hcl (leaf_mem _ (by decide)) h0)
      (Ext.refl _)
    have hCr0 := hkp.call (im_mem _ rfl) h0 hCr7
    have hg50 : IWGrow m5 m0 := hg57.trans hg0
    refine RefE.bindRun (s₀ := ⟨m0, Locals.init []⟩)
      (fun _ => checkDeclDefnE.k_check_div_mod_pin.none ..)
      (cdmp_specE p hX.dm n _ (r0.headD 0) (r0.tail.headD 0) vis q wn) (fun hG => hG.nv)
      (fun hG => hG.core)
      (cdmp_ref hX.dm hq hcl hkp hcrf n hn' hwnl hC0 hok5.envWF
        (ArrExt.decCI (L.Ind.IWGrow.ext hg0) hci7) hcin (pushOK fe5 a6 hok5 hstep5.ext)
        (ConRon.Bridge.denoteN_ext hnm4 hstep5.ext) hI0
        (ConRon.Bridge.PinsDenote.mono hstep5.ext _ _ hPD4) hCr0)
      fun r8 s8 fe8 a8 h8 _ hrun8 hQ8 => ?_
    rw [checkDeclDefnE.k_check_div_mod_pin.arm1]
    dsimp only at hQ8
    rw [hQ8.ret]
    have h8w := callW_of_callE h8
    obtain ⟨hst8, hsv8⟩ := gate_step hstep5 hsv5 hfl hQ8
    exact tailO fe8 s8.mem a8 hQ8.stage hsv8 hst8
      (ArrExt.decCI (L.Ind.IWGrow.ext (hg50.trans hQ8.grow)) hci5) ((hg5.trans hg50).trans hQ8.grow)
      (L.Arena.PinSetsR.step hPS0 hQ8.grow (hfr (by decide) h8w)) (hkp.call (im_mem _ rfl) h8w hCr0)
  -- (2) the byte array operations' gate
  have tailB : ∀ (fe5 : IFEnv) (m5 : Mem) (a5 : AState), StageC dn vis fe5 env m5 a5 →
      ConRon.Bridge.IFEnv.SameView fe5 fe → ConRon.Bridge.CoreStep ConAgua.lim env fe a4 a5 →
      decCI (erecP m5) q.toNat = some ci → IWGrow m m5 → PinSetsR m5 pins → L.Stubs.CrOK m5 →
      RefE (VerdictCtxU p) (checkDeclDefnE.j1 p n q wn vis m5)
        (do
          let b ← byteOpNames
          if b.contains (decI wn) = true then do
            let y ← checkByteOp V fe5 ci (decI wn)
            let d ← natDivModNames
            if d.contains (decI wn) = true then do
              let y ← checkDivModPin V pins y ci (decI wn)
              let y ← checkOfListGate V pins y ci (decI wn)
              pure (y.push ci)
            else do
              let y ← pure y
              let y ← checkOfListGate V pins y ci (decI wn)
              pure (y.push ci)
          else do
            let y ← pure fe5
            let d ← natDivModNames
            if d.contains (decI wn) = true then do
              let y ← checkDivModPin V pins y ci (decI wn)
              let y ← checkOfListGate V pins y ci (decI wn)
              pure (y.push ci)
            else do
              let y ← pure y
              let y ← checkOfListGate V pins y ci (decI wn)
              pure (y.push ci)) a5 (fun w fe' a' => CdaPost dn m w.1 w.2 fe' a') := by
    intro fe5 m5 a5 hC5 hsv5 hstep5 hci5 hg5 hPS5 hCr5
    have hok5 : FoldOK ConAgua.lim env fe5 a5 := (hok4.ofCore hstep5).sameView hsv5
    rw [checkDeclDefnE.j1.arm1]
    refine RefE.bindSim (fun _ => checkDeclDefnE.k_byte_op_has.none ..)
      (byteOpHas_sim hX.boh hX.bo.toMasterProg.lPinAt n hC5.stage hwnl)
      fun r6 bs m6 a6 _ _ ⟨e6, e6', hb6⟩ => ?_
    subst e6 e6'
    by_cases hb : r6.headD 0 = 0
    · have hno : bs.contains (decI wn) = false := by
        cases h : bs.contains (decI wn)
        · rfl
        · exact absurd (hb6.mpr h) (fun h' => h' hb)
      rw [checkDeclDefnE.k_byte_op_has.arm2 _ _ _ _ _ _ _ hb, hno]
      simp only [Bool.false_eq_true, ite_false, pure_bind]
      exact tailD fe5 m6 a6 hC5 hsv5 hstep5 hci5 hg5 hPS5 hCr5
    have hyes : bs.contains (decI wn) = true := hb6.mp hb
    rw [checkDeclDefnE.k_byte_op_has.arm1 _ _ _ _ _ _ _ hb, hyes]
    simp only [ite_true]
    refine RefE.bindRun (s₀ := ⟨m6, Locals.init []⟩)
      (fun _ => checkDeclDefnE.k_check_byte_op.none ..)
      (checkByteOp_specE p hX.bo.lCheckByteOp hX.bo.lByteOpEnvFail hX.bo.lCheckByteOpEqs
        hSn.lNatCertify n _ vis q wn) (fun hG => hG.nv) (fun hG => hG.core)
      (cbo_ref hX.bo hq hcl n hn' hwnl hC5 hok5.envWF hci5 hcin (pushOK fe5 a6 hok5 hstep5.ext)
        (ConRon.Bridge.denoteN_ext hnm4 hstep5.ext))
      fun r7 s7 fe7 a7 h7 _ hrun7 hQ7 => ?_
    rw [checkDeclDefnE.k_check_byte_op.arm1]
    dsimp only at hQ7
    rw [hQ7.ret]
    have h7w := callW_of_callE h7
    obtain ⟨hst7, hsv7⟩ := gate_step hstep5 hsv5 hfl hQ7
    exact tailD fe7 s7.mem a7 hQ7.stage hsv7 hst7
      (ArrExt.decCI (L.Ind.IWGrow.ext hQ7.grow) hci5) (hg5.trans hQ7.grow)
      (L.Arena.PinSetsR.step hPS5 hQ7.grow (hfr (by decide) h7w)) (hkp.call (im_mem _ rfl) h7w hCr5)
  -- (1) the structural gate's names
  refine RefE.bindSim (fun _ => checkDeclDefnE.k_nat_op_names.none ..)
    (natOpNames_ref hG n s4.mem a4 · · hT4.stage ·) fun r5 ns m5 a5 h5 hrun5 ⟨hS5, hg5, hd5⟩ => ?_
  obtain ⟨rfl, -⟩ := ConRon.Bridge.natOpNames_run hok4.check.pins hrun5
  rw [checkDeclDefnE.k_nat_op_names.arm1]
  have hT5 := StageT.of_leaf hcl (leaf_mem _ (by decide)) h5 hT4 hS5
  have hPS5 := L.Arena.PinSetsR.step hPS4 hg5 (hfr (by decide) h5)
  have hCr5 := hkp.call (im_mem _ rfl) h5 hCr4
  obtain ⟨hdl5, -⟩ := decRL0 hd5
  refine RefE.onlySim (fun _ => checkDeclDefnE.k_sl_contains.none ..)
    (Q := fun r m' => callW p n "sl_contains" [r5.headD 0, r5.tail.headD 0, wn] m5 = some (r, m'))
    (fun _ _ h => h) fun r6 m6 h6 => ?_
  obtain ⟨b6, a6, hrun6, hS6, hg6, hb6, -⟩ :=
    slContains_ref hG.lSlContains _ _ wn ns hwnl n m5 a5 r6 m6 ⟨hS5, hdl5⟩ h6
  obtain ⟨rfl, rfl⟩ : ns.contains (decI wn) = b6 ∧ a5 = a6 := by
    simpa [StateT.run, pure, StateT.pure, Except.pure] using hrun6
  have hT6 := StageT.of_leaf hcl (leaf_mem _ (by decide)) h6 hT5 hS6
  have hC6 := L.Ind.StageC.of_T hT6 hok4.check
  have hPS6 := L.Arena.PinSetsR.step hPS5 hg6 (hfr (by decide) h6)
  have hCr6 := hkp.call (im_mem _ rfl) h6 hCr5
  have hg46 : IWGrow s4.mem m6 := hg5.trans hg6
  have hci6 := ArrExt.decCI (L.Ind.IWGrow.ext hg46) hci4
  by_cases hb : r6.headD 0 = 0
  · have hno : ns.contains (decI wn) = false := by rw [← hb6, hb]; rfl
    rw [checkDeclDefnE.k_sl_contains.arm2 _ _ _ _ _ _ _ hb, hno]
    simp only [Bool.false_eq_true, ite_false, pure_bind]
    exact tailB fe m6 a5 hC6 (sameView_refl fe) (ConRon.Bridge.CoreStep.refl hok4.check) hci6
      (hgr4.trans hg46) hPS6 hCr6
  have hyes : ns.contains (decI wn) = true := by rw [← hb6]; exact bne_iff_ne.mpr hb
  rw [checkDeclDefnE.k_sl_contains.arm1 _ _ _ _ _ _ _ hb, hyes]
  simp only [ite_true]
  refine RefE.bindRun (s₀ := ⟨m6, Locals.init []⟩)
    (fun _ => checkDeclDefnE.k_check_structural_nat_pin.none ..)
    (snp_specE p hSn.snp hSn.snpFe2 hSn.lNatCertify n _ vis q wn) (fun hG => hG.nv)
    (fun hG => hG.core)
    (snp_ref hSn hq hcl n hn' hwnl hC6 hok4.envWF hci6 hcin (pushOK fe a5 hok4 (Ext.refl _)) hnm4)
    fun r7 s7 fe7 a7 h7 _ hrun7 hQ7 => ?_
  rw [checkDeclDefnE.k_check_structural_nat_pin.arm1]
  dsimp only at hQ7
  rw [hQ7.ret]
  have h7w := callW_of_callE h7
  obtain ⟨hst7, hsv7⟩ := gate_step (ConRon.Bridge.CoreStep.refl hok4.check) (sameView_refl fe) hfl hQ7
  exact tailB fe7 s7.mem a7 hQ7.stage hsv7 hst7
    (ArrExt.decCI (L.Ind.IWGrow.ext hQ7.grow) hci6) ((hgr4.trans hg46).trans hQ7.grow)
    (L.Arena.PinSetsR.step hPS6 hQ7.grow (hfr (by decide) h7w)) (hkp.call (im_mem _ rfl) h7w hCr6)

end L.Arena
