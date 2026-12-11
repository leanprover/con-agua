module

public import ConAgua.Arena.DeclNatGateT
public import ConAgua.Rom.PinSets
public import ConAgua.Arena.ConstsResolveFRefine2
public import ConAgua.Arena.DeclByteGateT
import ConAgua.Arena.StubNamesRefine
import ConAgua.Arena.StageC
import ConAgua.Arena.DeclByteGuard
import ConAgua.Arena.DeclNatPushPop
import ConAgua.Arena.IndSumSpec.ConsSumCtors
public import ConAgua.Arena.DeclDivModSpec.RomPinSets
public import ConAgua.Arena.DeclDivModSpec.DecCIDefnValue
public import ConAgua.Arena.CrOKFrame
import ConAgua.Arena.Frame
import ConAgua.Arena.BasisBlockC
import ConAgua.Arena.DeclKindEnvOne
import ConRon.Bridge.Checker.OfList
import ConRon.Bridge.Checker.Names
import ConAgua.Arena.DeclNatGate
import ConAgua.Arena.DeclNatGateSpec
import ConAgua.Arena.ErecVocab
import ConAgua.Arena.RefWalk
import ConAgua.Checker.NoVerdictTree
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import Std.WP.Triple.SpecLemmas
import all ConAgua.Arena.StubNames
import all ConAgua.Arena.DeclArmsStr

@[expose] public section

/-!
# The `String.ofList`/`Char.ofNat` gate under `StageC` (lane `ronsync17`, helper `ronsync17-oflist`)

`check_of_list_gate` (`DeclArmsStr.lean`), mirroring con-ron's `checkOfListGate_bridge`
(`Bridge/Checker/OfList.lean`). Its contract for the definition arm is `ColgSpec` (the arm,
`cdf_ref` in `DeclDefnT.lean`, consumes it as `snp_ref`, `cbo_ref` and `cdmp_ref`): at the
gate's index under `StageC`, the gate refines `checkOfListGate`, both outcomes, with the
structural gate's post (`SnpPost`). The name test (`of_list_gate_has`, `ofListGateHas_sim`) reads
the pin table only.
-/

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Arena

open L.Ind
open L.Rom (PinSetsR)
open ConRon.Bridge (StepOK PinsDenote CheckOK)

local notation "V" => ConLeche.CheckMode.verified

/-- **`of_list_gate_has(x)` refines `ofListGateNames`**, read as `contains`: the memory and the
twin's state unchanged (`olgW_iff`, `ofListGateNames_run`). -/
theorem ofListGateHas_sim {p : Prog}
    (hol : p.lookup "of_list_gate_has" = some L.Stubs.ofListGateHas)
    (hpin : p.lookup "pin_at" = some pinAtL) (n : Nat) {vis : Word} {fe : IFEnv} {m : Mem}
    {a : AState} {w : Word} (hS : StageR vis fe m a) (hw : w.toNat < 2 ^ 32) :
    Sim (callW p n "of_list_gate_has" [w] m) ofListGateNames a
      (fun r gs m' a' => m' = m ∧ a' = a ∧ (r.headD 0 ≠ 0 ↔ gs.contains (decI w) = true)) := by
  intro r m' hc
  cases n with
  | zero => simp [callW_zero] at hc
  | succ k =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (L.Stubs.olg_spec p hol hpin (k + 1) _ w) hc
  simp only at hW
  obtain ⟨hm, -, hiff⟩ := L.Stubs.olgW_iff hW
  have h0 : pinW m 0 ≠ 0 := fun h0 => by
    rw [L.Stubs.olgW.arm1, L.Stubs.pinAtW_none h0, L.Stubs.olgW.k_pin_at.none] at hW; cases hW
  have hF := hS.check.pins.full h0
  refine ⟨_, a, L.Stubs.ofListGateNames_run hF, hm.symm, rfl, ?_⟩
  rw [hiff, contains_map_decI_iff (k := .name) (L.Stubs.olWords_lt hF) hw]

/-- **The `String.ofList`/`Char.ofNat` gate's contract** (what `cdf_ref` consumes): at the gate's
index `fe` under `StageC`, the record `pw` decoding to the definition `ci` named `n`, the pushed
index's `StepOK`, the ROM's variant records `pins` (`PinSetsR`) and their denotations,
`check_of_list_gate(vis, pw, n)` refines `checkOfListGate`, both outcomes, with the structural
gate's post. -/
def ColgSpec (p : Prog) (dn : NIdx → Option ConLeche.Name) : Prop :=
  ∀ (k : Nat), k ≤ 2 ^ 62 → ∀ {pins : List INatOpPinSet} {pinsP : List ConLeche.NatOpPinSet}
    {vis pw n : Word} {fe : IFEnv} {env env2 : ConLeche.Env} {nm : ConLeche.Name}
    {ci : IConstantInfo} {m : Mem} {a : AState}, H n → StageC dn vis fe env m a →
    ConLeche.EnvWF env → decCI (erecP m) pw.toNat = some ci → ci.name = decI n →
    StepOK env2 (fe.push ci) a → denoteN a.store.ns (decI n) = some nm → PinSetsR m pins →
    PinsDenote a.store pins pinsP → L.Stubs.CrOK m →
    RefE (VerdictCtxU p) (callE p k "check_of_list_gate" [vis, pw, n] m)
      (checkOfListGate V pins fe ci (decI n)) a
      (fun v fe' a' => SnpPost dn vis fe env m v.2 (v.1.headD 0) fe' a a')

/-! ## The reads at the pushed view under `CoreS` -/

/-- **`defn_value` is its model** (generated). -/
l_model defnValue_specW (p : Prog) (hp : p.lookup "defn_value" = some defnValueL)
  fns [hp ↦ dvW list]
  specs [callW_spec p n "env_find"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  bind ntBW

/-- **`check_of_list_gate_at_fe2` is its model** (generated). -/
l_model checkOfListGateAtFe2_specW (p : Prog)
  (hp : p.lookup "check_of_list_gate_at_fe2" = some checkOfListGateAtFe2L)
  fns [hp ↦ colFe2W list]
  specs [callW_spec p n "env_find", callW_spec p n "string_of_list_ok",
    callW_spec p n "char_of_nat_ok", callW_spec p n "defn_value"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  bind ntBW

/-- `env_find`'s result read as `envFound` is the index's lookup. -/
theorem envFound_of_decFd {m : Mem} {r : List Word} {o : Option IConstantInfo} (h : decFd m r o) :
    envFound m (r.headD 0) (r.tail.headD 0) = o := by
  cases o with
  | none => simp only [decFd] at h; unfold envFound; rw [ite_eq_left h]
  | some ci =>
    obtain ⟨h1, h2⟩ := h
    unfold envFound; rw [ite_eq_right (by rw [h1]; decide), h2]

/-- **`defn_value(vis, c)` refines `defnValue`**: a read (the memory unchanged), the value word a
handle. -/
@[refines ConRon.Arena.defnValue]
theorem defnValue_call {p : Prog} (hM : MasterProg p) (hp : p.lookup "defn_value" = some defnValueL)
    {n : Nat} {m m' : Mem} {r : List Word} {vis c : Word} {fe : IFEnv} (hc : H c)
    (hE : EnvR m vis fe) (h : callW p n "defn_value" [vis, c] m = some (r, m')) :
    m' = m ∧ decOE r = defnValue fe (decI c) ∧ HW (r.tail.headD 0) := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (defnValue_specW p hp (n + 1) _ vis c) h
  change dvW p (n + 1) m vis c = some (r, s'.mem) at hW
  generalize s'.mem = m' at hW ⊢
  simp only [dvW] at hW
  rcases h1 : callW p n "env_find" [c, vis] m with _ | ⟨r₁, m₁⟩
  · rw [h1] at hW; cases hW
  rw [h1, bW_some] at hW
  obtain ⟨rfl, hfd⟩ := envFind_call hM c hc hE h1
  simp only [erRd_foldN] at hW
  unfold defnValue
  cases hf : fe.find? (decI c) with
  | none =>
    rw [hf] at hfd
    have hz : r₁.headD 0 = 0 := hfd
    rw [ite_eq_left hz, Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    exact ⟨rfl, rfl, by unfold HW; decide⟩
  | some ci =>
  rw [hf] at hfd
  obtain ⟨hf1, hci⟩ := hfd
  rw [ite_eq_right (by rw [hf1]; decide)] at hW
  generalize r₁.tail.headD 0 = q at hci hW
  rcases decCI_defn_cases hci with ⟨cv, v, hint, rfl, hk, -⟩ | ⟨w1, hw1, hne, hnd⟩
  rotate_left
  · have hk1 : ¬ erRd m₁ q = 1 := by rw [(erRd_of_erecP hw1).1]; exact hne
    simp only [ne_eq, hk1, not_false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    refine ⟨rfl, ?_, by unfold HW; decide⟩
    cases ci with
    | defnInfo cv v hint => exact absurd rfl (hnd cv v hint)
    | _ => rfl
  have hk1 : erRd m₁ q = 1 := by rw [(erRd_of_erecP hk).1]
  simp only [ne_eq, hk1, not_true_eq_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hW
  obtain ⟨rfl, rfl⟩ := hW
  obtain ⟨wv, -, hk5, hwl, hwd⟩ := decCI_defn_val hci
  have e5 : erRd m₁ (q + CI.defnValue) = wv := (erRdOK m₁).at _ rfl hk5
  refine ⟨rfl, ?_, ?_⟩
  · simp only [decOE, e5, List.headD_cons, List.tail_cons, show (1 : Word) ≠ 0 by decide, ↓reduceIte]
    rw [← hwd]; rfl
  · simp only [List.tail_cons, List.headD_cons, e5]; exact hwl

/-- The reads' result `[ok2, g, v]`: `ok2`, and `(g, v)` the stored value. -/
def decOL (r : List Word) : Bool × Option EIdx := (decBool r, decOE r.tail)

/-- **Core's `string_of_list_ok`/`char_of_nat_ok` refinements under `CoreS`** (lane `ronsync17`,
helper `ronsync17-core`: `sol_call`, `con_call`, `LitProjOfList.lean`), as the gate reads them. -/
structure OfListOkCalls (p : Prog) : Prop where
  sol : ∀ {n : Nat} {dn : NIdx → Option ConLeche.Name} {m m' : Mem} {a : AState} {vis : Word}
    {fe : IFEnv} {M : ModeMaps} {eb : Word} {r : List Word} {found q : Word},
    CoreS dn m a vis fe M eb → (found ≠ 0 → ∃ ci, decCI (erecP m) q.toNat = some ci) →
    callW p n "string_of_list_ok" [found, q] m = some (r, m') →
    CoreRef (stringOfListOk (envFound m found q)) a decBool dn m vis fe M eb r m'
  con : ∀ {n : Nat} {dn : NIdx → Option ConLeche.Name} {m m' : Mem} {a : AState} {vis : Word}
    {fe : IFEnv} {M : ModeMaps} {eb : Word} {r : List Word} {found q : Word},
    CoreS dn m a vis fe M eb → (found ≠ 0 → ∃ ci, decCI (erecP m) q.toNat = some ci) →
    callW p n "char_of_nat_ok" [found, q] m = some (r, m') →
    CoreRef (charOfNatOk (envFound m found q)) a decBool dn m vis fe M eb r m'

/-- The reads' program facts. -/
structure ColFe2Prog (p : Prog) : Prop where
  master : MasterProg p
  fe2 : p.lookup "check_of_list_gate_at_fe2" = some checkOfListGateAtFe2L
  dv : p.lookup "defn_value" = some defnValueL
  ok : OfListOkCalls p

/-- **`check_of_list_gate_at_fe2(vis, c, isOfList)` refines `checkOfListGateAtFe2` under
`CoreS`**: the definition's own shape (`string_of_list_ok`/`char_of_nat_ok`), then its stored value
(`defnValue_call`). -/
@[refines ConRon.Arena.checkOfListGateAtFe2]
theorem checkOfListGateAtFe2_core {p : Prog} (hp : ColFe2Prog p) {n : Nat}
    {dn : NIdx → Option ConLeche.Name} {m m' : Mem} {a : AState} {vis : Word} {fe : IFEnv}
    {M : ModeMaps} {eb : Word} {r : List Word} (hS : CoreS dn m a vis fe M eb) {c iso : Word}
    (hc : HW c) (h : callW p n "check_of_list_gate_at_fe2" [vis, c, iso] m = some (r, m')) :
    CoreRef (checkOfListGateAtFe2 fe (decI c) (iso != 0)) a decOL dn m vis fe M eb r m'
      (fun r => HW (r.tail.tail.headD 0)) := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (checkOfListGateAtFe2_specW p hp.fe2 (n + 1) _ vis c iso) h
  change colFe2W p (n + 1) m vis c iso = some (r, s'.mem) at hW
  generalize s'.mem = m' at hW ⊢
  simp only [colFe2W] at hW
  rcases h1 : callW p n "env_find" [c, vis] m with _ | ⟨r₁, m₁⟩
  · rw [h1] at hW; cases hW
  rw [h1, bW_some] at hW
  obtain ⟨rfl, hfd⟩ := envFind_call hp.master c hc hS.env h1
  have hdec : r₁.headD 0 ≠ 0 → ∃ ci, decCI (erecP m₁) (r₁.tail.headD 0).toNat = some ci := by
    intro h0
    cases hf : fe.find? (decI c) with
    | none => rw [hf] at hfd; exact absurd hfd h0
    | some ci => rw [hf] at hfd; exact ⟨ci, hfd.2⟩
  have hfound := envFound_of_decFd hfd
  -- the stored value, then the result
  have tail : ∀ {T : AM Bool} {r₃ : List Word} {m₃ : Mem},
      CoreRef T a decBool dn m₁ vis fe M eb r₃ m₃ →
      colFe2W.j1 p n vis c (r₃.headD 0) m₃ = some (r, m') →
      CoreRef (T >>= fun ok2 => pure (ok2, defnValue fe (decI c))) a decOL dn m₁ vis fe M eb r m'
        (fun r => HW (r.tail.tail.headD 0)) := by
    intro T r₃ m₃ hT hj
    refine coreRef_bind hT fun M₃ hS₃ => ?_
    unfold colFe2W.j1 at hj
    rcases h4 : callW p n "defn_value" [vis, c] m₃ with _ | ⟨r₄, m₄⟩
    · rw [h4] at hj; cases hj
    rw [h4, bW_some, Option.some.injEq, Prod.mk.injEq] at hj
    obtain ⟨rfl, rfl⟩ := hj
    obtain ⟨rfl, hv, hw⟩ := defnValue_call hp.master hp.dv hc hS₃.env h4
    refine coreRef_ret hS₃ ?_ (by simpa using hw)
    simp only [decOL, decBool, decOE, List.headD_cons, List.tail_cons] at hv ⊢
    rw [← hv]; rfl
  by_cases hi : iso = 0
  · rw [ite_eq_right (by simpa using hi)] at hW
    rcases h3 : callW p n "char_of_nat_ok" [r₁.headD 0, r₁.tail.headD 0] m₁ with _ | ⟨r₃, m₃⟩
    · rw [h3] at hW; cases hW
    rw [h3, bW_some] at hW
    have hT := hp.ok.con hS hdec h3
    rw [hfound] at hT
    unfold checkOfListGateAtFe2
    simp only [hi, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact tail hT hW
  · rw [ite_eq_left (by simpa using hi)] at hW
    rcases h3 : callW p n "string_of_list_ok" [r₁.headD 0, r₁.tail.headD 0] m₁ with _ | ⟨r₃, m₃⟩
    · rw [h3] at hW; cases hW
    rw [h3, bW_some] at hW
    have hT := hp.ok.sol hS hdec h3
    rw [hfound] at hT
    unfold checkOfListGateAtFe2
    have hb : (iso != 0) = true := by simpa using hi
    simp only [hb, ↓reduceIte]
    exact tail hT hW

/-! ## The gate -/

/-- **The model of `check_of_list_gate`, both outcomes**: the leaves through their `Option` models,
the gate past the reads through `callE`. -/
l_model checkOfListGate_specE (p : Prog) (hf : p.lookup "check_of_list_gate" = some checkOfListGateL)
  fns [hf ↦ colgE]
  specs [callW_spec p n "of_list_gate_has", callW_spec p n "rom_pin_sets", callW_spec p n "pin_at",
    callW_spec p n "env_row_get", callW_spec p n "env_push",
    callW_spec p n "check_of_list_gate_at_fe2", callW_spec p n "env_pop_temp",
    callW_spec p n "env_set_flags"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  heartbeats 400000 unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- The reads' closure (`check_of_list_gate_at_fe2` and its callees beyond `byteFns`), within the
byte gate's write set. -/
def olFe2Fns : List FnName :=
  byteFns ++ ["char_of_nat_ok", "check_of_list_gate_at_fe2", "const_e_zero", "defn_value",
    "list_char_ty", "string_of_list_ok"]

/-- **The program hypothesis**: the reads' closure writes only `byteA`, `byteC`. -/
def OlFe2Closed (p : Prog) : Prop := closedA p byteA byteC olFe2Fns = true

/-- **A call of `olFe2Fns` refining its twin under `CoreS` is a `Sim` under `StageT`** (as
`StageT.sim_byte`). -/
theorem StageT.sim_ol {α : Type} [Inhabited α] {p : Prog} (hcl : OlFe2Closed p) {f : FnName}
    (hf : f ∈ olFe2Fns) {n : Nat} {args : List Word} {T : AM α} {dec : List Word → α}
    {ok : List Word → Prop} {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv} {m : Mem}
    {a : AState} (hS : StageT dn vis fe m a)
    (hspec : ∀ (M : ModeMaps) (r : List Word) (m' : Mem), CoreS dn m a vis fe M 0 →
      callW p n f args m = some (r, m') → CoreRef T a dec dn m vis fe M 0 r m' ok) :
    Sim (callW p n f args m) T a (fun r x m' a' => StageT dn vis fe m' a' ∧ IWGrow m m' ∧
      MemFrame byteA byteC m m' ∧ dec r = x ∧ ok r) := by
  intro r m' e
  obtain ⟨M, hC⟩ := hS.core
  obtain ⟨hok, ⟨M', hC', -, -⟩, hres, hrh⟩ := hspec M r m' hC e
  have hfr : MemFrame byteA byteC m m' := (run_memFrame hcl hf (run_of_callW e)).1
  obtain ⟨hI, hG⟩ := hfr.byte_iw hS.stage.iw
  obtain ⟨hCR, hT⟩ := hC'.checkR
  exact ⟨_, _, L.Arena.AM.run_of_ok _ _ hok, ⟨⟨hCR, hI⟩, hT, by
    simp only [pinW, hfr.byte_pins]; exact hS.flag⟩, hG, hfr, hres.symm, hrh⟩

/-- What the gate past the reads gives besides the twin's run: `StageC` at its index, the growth,
`Ext`, the pins. -/
structure ColgAtPost (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv)
    (env : ConLeche.Env) (m m' : Mem) (a a' : AState) : Prop where
  stage : StageC dn vis fe env m' a'
  grow : IWGrow m m'
  ext : Ext a.store a'.store
  pins : a'.pins = a.pins

/-- **The contract of `check_of_list_gate_at`** (the gate past the reads at the pushed view): at
the popped index `fe` under `StageC`, the ROM's variant records `(vo, vl)`, the reads' results
`ok2`, `(g, v)` with the twin facts `checkOfListGateAtFe2_bridge` gives about them,
`check_of_list_gate_at(vo, vl, vis, n, iso, ok2, g, v)` refines `checkOfListGateAt`, both
outcomes. -/
def ColgAtSpec (p : Prog) (dn : NIdx → Option ConLeche.Name) : Prop :=
  ∀ (k : Nat), k ≤ 2 ^ 62 → ∀ {pins : List INatOpPinSet} {pinsP : List ConLeche.NatOpPinSet}
    {vo vl vis n iso ok2 g v : Word} {fe : IFEnv} {env env2 : ConLeche.Env} {nm : ConLeche.Name}
    {m : Mem} {a : AState}, H n → HW v → StageC dn vis fe env m a → ConLeche.EnvWF env →
    PinsIW m vo.toNat vl.toNat pins → PinsDenote a.store pins pinsP → L.Stubs.CrOK m →
    denoteN a.store.ns (decI n) = some nm →
    ((iso != 0) = true ↔ nm = ConLeche.stringOfListName) →
    ConLeche.ofListGateNames.contains nm = true →
    (∀ val, decOE [g, v] = some val → ∃ cv' v' hint',
      env2.find? nm = some (.defnInfo cv' v' hint') ∧ denoteE a.store val = some v' ∧
        v'.hasFvar = false) →
    (ok2 != 0) = (if nm = ConLeche.stringOfListName then ConLeche.stringOfListOk (env2.find? nm)
      else ConLeche.charOfNatOk (env2.find? nm)) →
    RefE (CoreStubsE p) (callE p k "check_of_list_gate_at" [vo, vl, vis, n, iso, ok2, g, v] m)
      (checkOfListGateAt V pins fe (decI n) (iso != 0) (ok2 != 0) (decOE [g, v])) a
      (fun w _ a' => ColgAtPost dn vis fe env m w.2 a a')

/-- The gate's program facts. -/
structure ColgProg (p : Prog) : Prop where
  dm : L.Ind.DmProg10 p
  fe2 : ColFe2Prog p
  colg : p.lookup "check_of_list_gate" = some checkOfListGateL
  olg : p.lookup "of_list_gate_has" = some L.Stubs.ofListGateHas
  ef : EnvFlagsProg p
  pop : p.lookup "env_pop_temp" = some envPopTempL
  cl : OlFe2Closed p

/-- **`check_of_list_gate(vis, pw, n)` refines `checkOfListGate` under `StageC`, both outcomes**
(con-ron's `checkOfListGate_bridge`): the name test (`ofListGateHas_sim`; any other name passes),
the ROM's variant records, `String.ofList`'s pin, the own row the push displaces, the push, the
reads at the pushed view under `StageT` there (`checkOfListGateAtFe2_core`, `TwinOK.of_parts`), the
pop (`pushPop_stage`: the popped index answers as `fe`), the flags set back, then the gate past
the reads (`ColgAtSpec`) at `vis`. -/
@[refines ConRon.Arena.checkOfListGate]
theorem colg_ref {p : Prog} (hP : ColgProg p) (hcl : LeafClosed p) (hkp : CrKeep p)
    {dn : NIdx → Option ConLeche.Name} (hAt : ColgAtSpec p dn) : ColgSpec p dn := by
  intro k hk pins pinsP vis pw n fe env env2 nm ci m a hn hC henv hci hname hok2 hnm hPS hPD hCr
  have hM := hP.fe2.master
  have hsv := ConRon.Bridge.IFEnv.sameView_popTemp fe ci
  refine RefE.mono (L.Ind.RefE.ofCallE (checkOfListGate_specE p hP.colg k ⟨m, Locals.init []⟩ vis pw n)
    (fun hG => hG.nv) (R := fun v fe' a' => SnpPost dn vis fe env m v.2 v.1 fe' a a') ?_)
    (fun w fe' a' h => by obtain ⟨s', hs', -, hR⟩ := h; rw [← hs']; exact hR)
  cases k with
  | zero => rw [colgE.eq_1]; exact RefE.of_cls0 (by simp)
  | succ k =>
  have hk' : k ≤ 2 ^ 62 := by omega
  rw [colgE.arm1]
  unfold checkOfListGate
  -- the name test
  refine RefE.bindSim (fun _ => colgE.k_of_list_gate_has.none ..)
    (ofListGateHas_sim hP.olg hM.lPinAt k hC.stage hn) fun r1 gs m1 a1 _ hrun1 ⟨e1, e1', hb1⟩ => ?_
  subst e1 e1'
  obtain ⟨-, hgs⟩ := ConRon.Bridge.ofListGateNames_contains hC.check.state hC.check.pins hnm hrun1
  by_cases hb : r1.headD 0 = 0
  · have hno : gs.contains (decI n) = false := by
      cases h : gs.contains (decI n)
      · rfl
      · exact absurd (hb1.mpr h) (fun h' => h' hb)
    rw [colgE.k_of_list_gate_has.arm1 _ _ _ _ _ _ _ hb, hno]
    simp only [Bool.not_false, ↓reduceIte]
    exact RefE.ret rfl ⟨hC, IWGrow.refl _, Ext.refl _, rfl, sameView_refl fe, rfl⟩
  have hyes : gs.contains (decI n) = true := hb1.mp hb
  rw [colgE.k_of_list_gate_has.arm2 _ _ _ _ _ _ _ hb, hyes]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hyes] at hgs
  -- the ROM's variant records
  refine RefE.onlySim (fun _ => colgE.k_rom_pin_sets.none ..)
    (Q := fun r m' => callW p k "rom_pin_sets" [] m1 = some (r, m')) (fun _ _ h => h)
    fun r0 m0 h0 => ?_
  rw [colgE.k_rom_pin_sets.arm1]
  obtain ⟨hS0, hg0, -, hI0⟩ := romPinSets_ref hP.dm hC.stage hPS h0
  have hf0 := callW_leafFrame hcl (leaf_mem _ (by decide)) h0
  have hC0 := StageC.of_frame hC hS0 hC.check hf0 (Ext.refl _)
  have hci0 := ArrExt.decCI (L.Ind.IWGrow.ext hg0) hci
  have hCr0 := hkp.call (im_mem _ rfl) h0 hCr
  -- `String.ofList`'s pin
  refine RefE.bindSim (fun _ => colgE.k_pin_at.none ..)
    (pinAt_ref p hM.lPinAt 6 k m0 a1 · · hC0.stage ·) fun r2 sl m2 a2 h2 hrun2 ⟨hS2, hg2, hlt2, hd2⟩ => ?_
  obtain ⟨rfl, dsl⟩ := ConRon.Bridge.pinAt_run (x := ConLeche.stringOfListName) hC.check.pins rfl hrun2
  rw [colgE.k_pin_at.arm1]
  have hf2 := callW_leafFrame hcl (leaf_mem _ (by decide)) h2
  have hC2 := StageC.of_frame hC0 hS2 hC.check hf2 (Ext.refl _)
  have hCr2 := hkp.call (im_mem _ rfl) h2 hCr0
  obtain ⟨-, rfl⟩ := hd2
  have hiso : ((decI n : NIdx) == decI (r2.headD 0)) = true ↔ nm = ConLeche.stringOfListName :=
    ConRon.Bridge.beq_handle_iff hC.check.state.wf hnm dsl
  have hisoW : ((if n = r2.headD 0 then (1 : Word) else 0) != 0) = ((decI n : NIdx) == decI (r2.headD 0)) := by
    rw [decI_beq _ _ hn hlt2]
    by_cases e : n = r2.headD 0
    · rw [ite_eq_left e]; simp [e]
    · rw [ite_eq_right e]; simpa using e
  generalize hio : (if n = r2.headD 0 then (1 : Word) else 0) = iso at hisoW ⊢
  rw [← hisoW]
  rw [← hisoW] at hiso
  have hci2 := ArrExt.decCI (L.Ind.IWGrow.ext hg2) hci0
  -- the own row the push displaces
  refine RefE.onlySim (fun _ => colgE.k_env_row_get.none ..) (fun _ _ h => h) fun r3 m3 h3 => ?_
  obtain ⟨s3, hs3, hm3, -, hr3⟩ := triple_of_callW (s₀ := ⟨m2, Locals.init []⟩)
    (envRowGet_spec p hM.lEnvRowGet k _ n) h3
  have hm3' : m3 = m2 := by rw [← hs3, hm3]
  subst hm3'
  rw [colgE.k_env_row_get.arm1, hr3]
  simp only [List.headD_cons, List.tail_cons]
  -- the push
  refine RefE.onlySim (fun _ => colgE.k_env_push.none ..) (fun _ _ h => h) fun r4 m4 h4 => ?_
  rw [colgE.k_env_push.arm1]
  obtain ⟨hS4, hg4⟩ := envPush_stage hP.ef h4 hC2.stage hci2
  have hf4 := callW_leafFrame hcl (leaf_mem _ (by decide)) h4
  have hT4 : StageT dn (r4.headD 0) (fe.push ci) m4 a2 :=
    ⟨hS4, TwinOK.of_parts hC2.check hok2.ienv (hC2.mem.leaf hf4),
      by rw [pinW_leafAt hf4]; exact hC2.flag⟩
  have hCr4 := hkp.call (im_mem _ rfl) h4 hCr2
  -- the reads at the pushed view
  refine RefE.bindSim (fun _ => colgE.k_check_of_list_gate_at_fe2.none ..)
    (StageT.sim_ol hP.cl (by decide) hT4 fun _ _ _ hS h => checkOfListGateAtFe2_core hP.fe2 hS hn h)
    fun r5 x5 m5 a5 h5 hrun5 ⟨hT5, hg5, hfr5, hx5, hw5⟩ => ?_
  rw [colgE.k_check_of_list_gate_at_fe2.arm1]
  have hCr5 := hkp.call (im_mem _ rfl) h5 hCr4
  rcases x5 with ⟨ok2b, val2⟩
  obtain ⟨c5, hok2eq, hval⟩ := ConRon.Bridge.checkOfListGateAtFe2_bridge hC2.check hok2 hnm hiso hrun5
  -- the pop
  refine RefE.onlySim (fun _ => colgE.k_env_pop_temp.none ..) (fun _ _ h => h) fun r6 m6 h6 => ?_
  rw [colgE.k_env_pop_temp.arm1]
  obtain ⟨hS6, hg6, hr6⟩ := pushPop_stage hP.ef hP.pop hC2.stage hci2 hname hn h4 hT5.stage
    (hg4.trans hg5) hfr5.byte_ownC h6
  have hf6 := callW_leafFrame hcl (leaf_mem _ (by decide)) h6
  have hCr6 := hkp.call (im_mem _ rfl) h6 hCr5
  -- the flags set back
  refine RefE.onlySim (fun _ => colgE.k_env_set_flags.none ..) (fun _ _ h => h) fun r7 m7 h7 => ?_
  rw [colgE.k_env_set_flags.arm1]
  obtain ⟨hS7, hg7, -⟩ := setFlags_stage hP.ef hS6 hC2.stage.check.env.natLit
    hC2.stage.check.env.strLit h7
  have hf7 := callW_leafFrame hcl (leaf_mem _ (by decide)) h7
  have hCr7 := hkp.call (im_mem _ rfl) h7 hCr6
  rw [hname] at hS7 hsv
  have hck7 : CheckOK false env
      (((fe.push ci).popTemp (decI n) fe.idx[decI n]?).setFlags fe.natLit fe.strLit) a5 :=
    c5.ok.congr_find hsv.find hsv.tbls hsv.base (hsv.flags hC2.check.ienv.flags)
  have hC7 : StageC dn vis
      (((fe.push ci).popTemp (decI n) fe.idx[decI n]?).setFlags fe.natLit fe.strLit) env m7 a5 :=
    ⟨hr6 ▸ hS7, hck7, (hT5.twin.mem.leaf hf6).leaf hf7,
      by rw [pinW_leafAt hf7, pinW_leafAt hf6]; exact hT5.flag⟩
  have hg07 : IWGrow m0 m7 := (((hg2.trans hg4).trans hg5).trans hg6).trans hg7
  -- the reads' words, as the twin's
  simp only [decOL, decBool, Prod.mk.injEq] at hx5
  obtain ⟨rfl, rfl⟩ := hx5
  have hdo : decOE r5.tail = decOE [r5.tail.headD 0, r5.tail.tail.headD 0] := by
    simp only [decOE, List.headD_cons, List.tail_cons]; rfl
  rw [hdo] at hval ⊢
  rw [hr6]
  -- the gate past the reads
  refine RefE.bindE (fun _ => colgE.k_check_of_list_gate_at.none ..) (fun hG => hG.core)
    (hAt k hk' hn hw5 hC7 henv (hI0.grow hg07)
      (ConRon.Bridge.PinsDenote.mono c5.ext _ _ hPD) hCr7 (ConRon.Bridge.denoteN_ext hnm c5.ext)
      hiso hgs.symm hval hok2eq)
    fun ⟨r8, m8⟩ u a8 _ hQ8 => ?_
  rw [colgE.k_check_of_list_gate_at.arm1]
  exact RefE.ret rfl ⟨hQ8.stage, ((hg0.trans hg07).trans hQ8.grow), c5.ext.trans hQ8.ext, rfl, hsv,
    by rw [hQ8.pins, c5.pins]⟩

end L.Arena
