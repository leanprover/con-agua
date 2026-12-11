module

public import ConAgua.Arena.DeclNatGateT
public import ConAgua.Rom.PinSets
public import ConAgua.Arena.ConstsResolveFRefine2
public import ConAgua.Arena.DeclByteGateT
import ConAgua.Arena.StubNamesRefine
import ConAgua.Arena.StageC
import ConAgua.Arena.DeclNatGate
import ConAgua.Arena.DeclNatGateSpec
import ConAgua.Arena.ErecVocab
import ConAgua.Arena.RefWalk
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
open ConRon.Bridge (StepOK PinsDenote)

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
    RefE (CoreStubsE p) (callE p k "check_of_list_gate" [vis, pw, n] m)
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

end L.Arena
