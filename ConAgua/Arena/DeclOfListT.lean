module

public import ConAgua.Arena.DeclNatGateT
public import ConAgua.Rom.PinSets
public import ConAgua.Arena.ConstsResolveFRefine2
import ConAgua.Arena.StubNamesRefine
import ConAgua.Arena.StageC
import ConAgua.Arena.RefWalk
import all ConAgua.Arena.StubNames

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

end L.Arena
