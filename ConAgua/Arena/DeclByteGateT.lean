module

public import ConAgua.Arena.DeclByteTower
public import ConAgua.Arena.DeclNatGateT
import ConAgua.Arena.StageC
import ConRon.Bridge.Checker.ByteOp
import ConAgua.Arena.IndSumSpec.ConsSumCtors
import ConAgua.Arena.ExprMk
import ConAgua.Arena.InferLeaves
import ConAgua.Arena.DefEqMid
import ConAgua.Arena.DeclNatGate
import ConAgua.Arena.RefWalk
import ConAgua.Checker.NoVerdictTree
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import Std.WP.Triple.SpecLemmas
import all ConAgua.Arena.DeclArmsByte
import all ConAgua.Arena.LitProj

@[expose] public section

/-!
# The certified byte array operations' gate under `StageC` (lane `ronsync17`, helper `ronsync17-byte2`)

`check_byte_op` (`DeclArmsByte.lean`), mirroring con-ron's `checkByteOp_bridge`
(`Bridge/Checker/ByteOp.lean`) as `snp_ref` mirrors `checkStructuralNatPin_bridge`
(`DeclNatGateT.lean`):

* the reads at the pushed view (`check_byte_op_at_fe2`) under `CoreS` (`checkByteOpAtFe2_core`:
  the guard, the operation's pinned type, the stored value), lifted to `StageT` at the pushed view
  (`StageT.sim_byte`), the twin's invariants there from `CheckOK` at the gate's index and the
  pushed index's `IFEnvOK` (`TwinOK.of_parts`);
* the tower at the popped view (`byteOpTowerOk_call`), lifted the same way, `CheckOK` after from
  con-ron's `byteOpTowerOk_spec`;
* the recurrences (`byte_op_equations`, `subst_const0_pairs`) and their certificate (`cert_ref` at
  depth 3), as `snp_ref`'s; the declines (`byte_op_env_fail`, `check_byte_op_eqs`' failure arms)
  are the twin's `notImplemented` failures.
-/

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Arena

open L.Ind
open ConRon.Bridge (CheckOK StepOK)

/-! ## `byte_op_stored_ok` and the reads at the pushed view under `CoreS` -/

/-- **`check_byte_op_at_fe2` is its model** (generated). -/
l_model checkByteOpAtFe2_specW (p : Prog)
  (hp : p.lookup "check_byte_op_at_fe2" = some checkByteOpAtFe2L)
  fns [hp ↦ cbFe2W list]
  specs [callW_spec p n "byte_op_guard", callW_spec p n "byte_op_stored_ok",
    callW_spec p n "env_find"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  bind ntBW

/-- The reads' result: `(0, _)` none, `(1, v)` the stored value. -/
def decOE (r : List Word) : Option EIdx := if r.headD 0 = 0 then none else some (decE (r.tail.headD 0))

/-- The lookups of the gate's proofs. -/
structure ByteGateProg (p : Prog) : Prop extends ByteTowerProg p, SnpProg p where
  lCbFe2 : p.lookup "check_byte_op_at_fe2" = some checkByteOpAtFe2L
  lByteOpEnvFail : p.lookup "byte_op_env_fail" = some byteOpEnvFailL
  lCheckByteOpEqs : p.lookup "check_byte_op_eqs" = some checkByteOpEqsL
  lCheckByteOp : p.lookup "check_byte_op" = some checkByteOpL
  eqsLeaf : "byte_op_equations" ∈ leafFns

section core
variable {p : Prog} (hp : ByteGateProg p) {n : Nat} {dn : NIdx → Option ConLeche.Name} {m m' : Mem}
  {a : AState} {vis : Word} {fe : IFEnv} {M : ModeMaps} {eb : Word} {r : List Word}
include hp

omit hp in
/-- **A call whose handle is the result** (`r := call f(…); return r`). -/
theorem call_lastH {T : AM EIdx} {f : FnName} {args : List Word}
    (hW : ntBW (callW p n f args m) (fun ρ μ => some ([ρ.headD 0], μ)) = some (r, m'))
    (hC : ∀ r₁ m₁, callW p n f args m = some (r₁, m₁) →
      CoreRef T a decH dn m vis fe M eb r₁ m₁) :
    CoreRef T a decH dn m vis fe M eb r m' := by
  rcases h1 : callW p n f args m with _ | ⟨r₁, m₁⟩
  · rw [h1] at hW; cases hW
  rw [h1, bW_some, Option.some.injEq, Prod.mk.injEq] at hW
  obtain ⟨rfl, rfl⟩ := hW
  obtain ⟨h1', h2, h3, h4⟩ := hC r₁ m₁ h1
  exact ⟨h1', h2, by rw [h3]; rfl, h4⟩

/-- **A pin read, then the rest** (no memory written; the pin a handle). -/
theorem pin_bind {β : Type} [Inhabited β] {f : NIdx → AM β} {dec : List Word → β}
    {ok : List Word → Prop} (hS : CoreS dn m a vis fe M eb) {i : Word} {rp : List Word} {mp : Mem}
    (hc : callW p n "pin_at" [i] m = some (rp, mp))
    (h : mp = m → HW (rp.headD 0) → CoreRef (f (decI (rp.headD 0))) a dec dn m vis fe M eb r m' ok) :
    CoreRef (pinAt i.toNat >>= f) a dec dn m vis fe M eb r m' ok := by
  obtain ⟨s', rfl, hm, -, hpw, -⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (pinAt_refines p hp.lPinAt n _ a ⟨fun _ => hS.pins⟩ i) hc
  exact pin_stepAny p hp.toByteTowerProg.toStrLitProg hS hc (h hm hpw)

/-- **`arrow_consts` refines `arrowConsts` under `CoreS`.** -/
theorem arrowConsts_core (hS : CoreS dn m a vis fe M eb) {x y : Word} (hx : HW x) (hy : HW y)
    (h : callW p n "arrow_consts" [x, y] m = some (r, m')) :
    CoreRef (arrowConsts (decI x) (decI y)) a decH dn m vis fe M eb r m' := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (arrowConsts_specW p hp.lArrowConsts (n + 1) _ x y) h
  change arrowConstsW p (n + 1) m x y = some (r, s'.mem) at hW
  generalize s'.mem = m' at hW ⊢
  rw [arrowConstsW.arm1] at hW
  unfold arrowConsts
  have hL := hp.toByteTowerProg.toStrLitProg
  rcases h1 : callW p n "const_e" [x] m with _ | ⟨r₁, m₁⟩
  · rw [h1] at hW; cases hW
  rw [h1, bW_some] at hW
  refine coreRef_bind (constE_call p hL hS hx h1) fun M₁ hS₁ => ?_
  rcases h2 : callW p n "const_e" [y] m₁ with _ | ⟨r₂, m₂⟩
  · rw [h2] at hW; cases hW
  rw [h2, bW_some] at hW
  refine coreRef_bind (constE_call p hL hS₁ hy h2) fun M₂ hS₂ => ?_
  refine call_lastH hW fun r₃ m₃ h3 => ?_
  obtain ⟨s₃, hs₃, -, hmk⟩ := triple_of_callW (s₀ := ⟨m₂, Locals.init []⟩)
    (mkForall_spec p hp.lDerB hp.lForallFind hp.lForallPush hp.lInternForall hp.lMkForall n _
      (r₁.headD 0) (r₂.headD 0)) h3
  rw [hs₃] at hmk
  exact mkForall_core hS₂ _ _ r₃ hmk

/-- **`byte_op_ty` refines `byteOpTy` under `CoreS`**: the pins, then the three-way choice. -/
theorem byteOpTy_core (hS : CoreS dn m a vis fe M eb) {c : Word} (hc : HW c)
    (h : callW p n "byte_op_ty" [c] m = some (r, m')) :
    CoreRef (byteOpTy (decI c)) a decH dn m vis fe M eb r m' := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (byteOpTy_specW p hp.lByteOpTy (n + 1) _ c) h
  change byteOpTyW p (n + 1) m c = some (r, s'.mem) at hW
  generalize s'.mem = m' at hW ⊢
  rw [byteOpTyW.arm1] at hW
  unfold byteOpTy pinByteArraySize pinByteArrayGetAsNat pinByteArray pinNat pinUInt8
  have hL := hp.toByteTowerProg.toStrLitProg
  rcases h1 : callW p n "pin_at" [64] m with _ | ⟨r₁, m₁⟩
  · rw [h1] at hW; cases hW
  rw [h1, bW_some] at hW
  refine pin_bind hp hS h1 fun e1 hr1 => ?_
  subst e1
  rcases h2 : callW p n "pin_at" [65] m₁ with _ | ⟨r₂, m₂⟩
  · rw [h2] at hW; cases hW
  rw [h2, bW_some] at hW
  refine pin_bind hp hS h2 fun e2 hr2 => ?_
  subst e2
  rcases h3 : callW p n "pin_at" [54] m₂ with _ | ⟨r₃, m₃⟩
  · rw [h3] at hW; cases hW
  rw [h3, bW_some] at hW
  refine pin_bind hp hS h3 fun e3 hr3 => ?_
  subst e3
  rcases h4 : callW p n "pin_at" [1] m₃ with _ | ⟨r₄, m₄⟩
  · rw [h4] at hW; cases hW
  rw [h4, bW_some] at hW
  refine pin_bind hp hS h4 fun e4 hr4 => ?_
  subst e4
  rw [decI_beq _ _ hc hr1, decI_beq _ _ hc hr2]
  by_cases c1 : c = r₁.headD 0
  · rw [ite_eq_left c1] at hW
    simp only [c1, decide_true, ↓reduceIte]
    exact call_lastH hW fun _ _ h5 => arrowConsts_core hp hS hr3 hr4 h5
  rw [ite_eq_right c1] at hW
  simp only [c1, decide_false, Bool.false_eq_true, ↓reduceIte]
  by_cases c2 : c = r₂.headD 0
  · rw [ite_eq_left c2] at hW
    simp only [c2, decide_true, ↓reduceIte]
    rcases h5 : callW p n "const_e" [r₃.headD 0] m₄ with _ | ⟨r₅, m₅⟩
    · rw [h5] at hW; cases hW
    rw [h5, bW_some] at hW
    refine coreRef_bind (constE_call p hL hS hr3 h5) fun M₅ hS₅ => ?_
    rcases h6 : callW p n "arrow_consts" [r₄.headD 0, r₄.headD 0] m₅ with _ | ⟨r₆, m₆⟩
    · rw [h6] at hW; cases hW
    rw [h6, bW_some] at hW
    refine coreRef_bind (arrowConsts_core hp hS₅ hr4 hr4 h6) fun M₆ hS₆ => ?_
    refine call_lastH hW fun r₇ m₇ h7 => ?_
    obtain ⟨s₇, hs₇, -, hmk⟩ := triple_of_callW (s₀ := ⟨m₆, Locals.init []⟩)
      (mkForall_spec p hp.lDerB hp.lForallFind hp.lForallPush hp.lInternForall hp.lMkForall n _
        (r₅.headD 0) (r₆.headD 0)) h7
    rw [hs₇] at hmk
    exact mkForall_core hS₆ _ _ r₇ hmk
  rw [ite_eq_right c2] at hW
  simp only [c2, decide_false, Bool.false_eq_true, ↓reduceIte]
  rcases h5 : callW p n "pin_at" [59] m₄ with _ | ⟨r₅, m₅⟩
  · rw [h5] at hW; cases hW
  rw [h5, bW_some] at hW
  refine pin_bind hp hS h5 fun e5 hr5 => ?_
  subst e5
  exact call_lastH hW fun _ _ h6 => arrowConsts_core hp hS hr4 hr5 h6

/-- **`byte_op_stored_ok` refines `byteOpStoredOk` under `CoreS`.** -/
theorem byteOpStoredOk_core (hS : CoreS dn m a vis fe M eb) {c : Word} (hc : HW c)
    (h : callW p n "byte_op_stored_ok" [vis, c] m = some (r, m')) :
    CoreRef (byteOpStoredOk fe (decI c)) a decBool dn m vis fe M eb r m' := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (byteOpStoredOk_specW p hp.lByteOpStoredOk (n + 1) _ vis c) h
  change byteOpStoredOkW p (n + 1) m vis c = some (r, s'.mem) at hW
  generalize s'.mem = m' at hW ⊢
  rw [byteOpStoredOkW.arm1] at hW
  unfold byteOpStoredOk
  rcases h1 : callW p n "byte_op_ty" [c] m with _ | ⟨r₁, m₁⟩
  · rw [h1] at hW; cases hW
  rw [h1, bW_some] at hW
  have hT := byteOpTy_core hp hS hc h1
  refine coreRef_bind hT fun M₁ hS₁ => ?_
  rcases h2 : callW p n "env_find" [c, vis] m₁ with _ | ⟨r₂, m₂⟩
  · rw [h2] at hW; cases hW
  rw [h2, bW_some] at hW
  obtain ⟨e2, hfd⟩ := envFind_call hp.toMasterProg c hc hS₁.env h2
  subst m₂
  rcases h3 : callW p n "defn_lp_free_ty_is" [r₂.headD 0, r₂.tail.headD 0, r₁.headD 0] m₁ with
    _ | ⟨r₃, m₃⟩
  · rw [h3] at hW; cases hW
  rw [h3, bW_some, Option.some.injEq, Prod.mk.injEq] at hW
  obtain ⟨rfl, rfl⟩ := hW
  obtain ⟨e3, hd⟩ := defnLpFreeTyIs_call hp.lDefnLpFreeTyIs hfd hT.resOk h3
  subst m₃
  refine coreRef_ret hS₁ ?_ (by unfold ResH HW; have := hd.2; simp only [List.headD_cons]; omega)
  change _ = (r₃.headD 0 != 0)
  rw [hd.1]; rfl

/-- **`check_byte_op_at_fe2` refines `checkByteOpAtFe2` under `CoreS`**: the guard, the pinned
type, then the stored definition's value (a returning run found it: the twin's internal error is
no run of L). -/
@[refines ConRon.Arena.checkByteOpAtFe2]
theorem checkByteOpAtFe2_core (hS : CoreS dn m a vis fe M eb) {c : Word} (hc : HW c)
    (h : callW p n "check_byte_op_at_fe2" [vis, c] m = some (r, m')) :
    CoreRef (checkByteOpAtFe2 fe (decI c)) a decOE dn m vis fe M eb r m' ResW := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (checkByteOpAtFe2_specW p hp.lCbFe2 (n + 1) _ vis c) h
  change cbFe2W p (n + 1) m vis c = some (r, s'.mem) at hW
  generalize s'.mem = m' at hW ⊢
  rw [cbFe2W.eq_2] at hW
  unfold checkByteOpAtFe2
  have hR0 : ResW [0, 0] := by unfold ResW HW; decide
  rcases h1 : callW p n "byte_op_guard" [vis, c] m with _ | ⟨r₁, m₁⟩
  · rw [h1] at hW; cases hW
  rw [h1, bW_some] at hW
  refine coreRef_bind (byteOpGuard_call hp.toByteGuardProg hS hc h1) fun M₁ hS₁ => ?_
  by_cases g1 : r₁.headD 0 = 0
  · rw [ite_eq_left g1, Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    have hb : decBool r₁ = false := by unfold decBool; rw [g1]; rfl
    rw [hb]; exact coreRef_ret hS₁ rfl hR0
  rw [ite_eq_right g1] at hW
  have hb : decBool r₁ = true := by unfold decBool; simpa using g1
  rw [hb]
  rcases h2 : callW p n "byte_op_stored_ok" [vis, c] m₁ with _ | ⟨r₂, m₂⟩
  · rw [h2] at hW; cases hW
  rw [h2, bW_some] at hW
  refine coreRef_bind (byteOpStoredOk_core hp hS₁ hc h2) fun M₂ hS₂ => ?_
  by_cases g2 : r₂.headD 0 = 0
  · rw [ite_eq_left g2, Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    have hb : decBool r₂ = false := by unfold decBool; rw [g2]; rfl
    simp only [hb, Bool.not_false, ↓reduceIte]
    exact coreRef_ret hS₂ rfl hR0
  rw [ite_eq_right g2] at hW
  have hb2 : decBool r₂ = true := by unfold decBool; simpa using g2
  simp only [hb2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rcases h3 : callW p n "env_find" [c, vis] m₂ with _ | ⟨r₃, m₃⟩
  · rw [h3] at hW; cases hW
  rw [h3, bW_some] at hW
  obtain ⟨e3, hfd⟩ := envFind_call hp.toMasterProg c hc hS₂.env h3
  subst m₃
  simp only [erRd_foldN] at hW
  unfold defnValue
  cases hf : fe.find? (decI c) with
  | none =>
    rw [hf] at hfd
    have hz : r₃.headD 0 = 0 := hfd
    rw [ite_eq_left hz] at hW; cases hW
  | some ci =>
  rw [hf] at hfd
  obtain ⟨hf1, hci⟩ := hfd
  rw [ite_eq_right (by rw [hf1]; decide)] at hW
  generalize r₃.tail.headD 0 = q at hci hW
  rcases decCI_defn_cases hci with ⟨cv, v, hint, rfl, hk, -⟩ | ⟨w1, hw1, hne, -⟩
  rotate_left
  · have hk1 : ¬ erRd m₂ q = 1 := by rw [(erRd_of_erecP hw1).1]; exact hne
    simp only [hk1, ne_eq, not_false_eq_true, ↓reduceIte, reduceCtorEq] at hW
  have hk1 : erRd m₂ q = 1 := by rw [(erRd_of_erecP hk).1]
  simp only [hk1, ne_eq, not_true_eq_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hW
  obtain ⟨rfl, rfl⟩ := hW
  obtain ⟨wv, -, hk5, hwl, hwd⟩ := decCI_defn_val hci
  have e5 : erRd m₂ (q + CI.defnValue) = wv := (erRdOK m₂).at _ rfl hk5
  refine coreRef_ret hS₂ ?_ ?_
  · simp only [decOE, e5, List.headD_cons, List.tail_cons, show (1 : Word) ≠ 0 by decide,
      ↓reduceIte]
    rw [← hwd]; rfl
  · unfold ResW HW; simp only [List.headD_cons, List.tail_cons, e5]; exact ⟨by decide, hwl⟩

end core

/-! ## The gate's models, both outcomes -/

/-- **The model of `byte_op_env_fail`**: the decline. -/
l_model byteOpEnvFail_specE (p : Prog) (hf : p.lookup "byte_op_env_fail" = some byteOpEnvFailL)
  fns [hf ↦ byteOpEnvFailE] specs [callW_spec p n "pin_at"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  heartbeats 400000 unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **The model of `check_byte_op_eqs`, both outcomes**: the leaves through their `Option` models,
`certify_eqs` through its model. -/
l_model checkByteOpEqs_specE (p : Prog) (hf : p.lookup "check_byte_op_eqs" = some checkByteOpEqsL)
  (hc : p.lookup "certify_eqs" = some certifyEqsL)
  fns [hf ↦ cboEqsE]
  specs [callW_spec p n "byte_op_equations", callW_spec p n "subst_const0_pairs",
    certifyEqs_specE p hc n, callW_spec p n "pin_at"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  heartbeats 400000 unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **The model of `check_byte_op`, both outcomes**: the reads at the pushed view and the tower
through their `Option` models, the declines and the recurrences through theirs. -/
l_model checkByteOp_specE (p : Prog) (hf : p.lookup "check_byte_op" = some checkByteOpL)
  (he : p.lookup "byte_op_env_fail" = some byteOpEnvFailL)
  (hq : p.lookup "check_byte_op_eqs" = some checkByteOpEqsL)
  (hc : p.lookup "certify_eqs" = some certifyEqsL)
  fns [hf ↦ cboE]
  specs [callW_spec p n "env_row_get", callW_spec p n "env_push",
    callW_spec p n "check_byte_op_at_fe2", callW_spec p n "env_pop_temp",
    callW_spec p n "env_set_flags", byteOpEnvFail_specE p he n,
    callW_spec p n "byte_op_tower_ok", checkByteOpEqs_specE p hq hc n]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  heartbeats 400000 unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-! ## The gate's frames, the twin's invariants at the pushed view, the declines -/

/-- A frame of `byteFns` keeps the own rows' counters. -/
theorem MemFrame.byte_ownC {m m' : Mem} (hf : MemFrame byteA byteC m m') : ownC m' = ownC m := by
  refine ownC_frame hf ?_ (by
    simp only [byteC, List.mem_filter, decide_eq_true_eq, not_and, Decidable.not_not]
    intro _; trivial)
  intro b hb g t e
  subst e
  simp only [byteA, List.mem_filter, decide_eq_true_eq] at hb
  have := oix_arr g t
  omega

/-- **`TwinOK` from con-ron's invariants at an index answering some environment** (`IFEnvOK`): the
store's well-formedness, the caches and the pins of a `CheckOK` (at any index), the index's own
`IFEnvOK`, the memory's half. -/
theorem TwinOK.of_parts {dn : NIdx → Option ConLeche.Name} {m : Mem} {a : AState} {fe fe2 : IFEnv}
    {env env2 : ConLeche.Env} (hok : ConRon.Bridge.CheckOK false env fe a)
    (hi : ConRon.Bridge.IFEnvOK env2 fe2 a) (hm : TwinMem dn m a) : TwinOK dn m a fe2 := by
  have hwf := hok.state.wf
  obtain ⟨rk, hw⟩ := hwf
  have hLs : LsStoreWF a.store.lss := hw.lss
  have hL : LStoreWF a.store.ls := hLs.ls
  have hc := hok.caches
  have hp := hok.pins
  refine ⟨hc.readL, hc.readLs, hw.nsWF, hm.erec, hm.spn, hm.memos, hm.bstk, ?_⟩
  refine ⟨fun x u hv => ?_, fun x c us hv => ?_, hp.zeroLevel, ⟨_, hp.emptyLevels⟩, hc.readN,
    fun c ci hf => ?_, fun c tbl hf => ?_, fun u hu => denoteL_of_viewW hL hu,
    fun us hus => ?_, hm.dnN, fun c cv mI rP isK rules hf r hr lvls pins hfi u hu => ?_,
    fun c cv mI rP isK rules hf r hr lvls hfi u hu => ?_⟩
  · exact denoteL_of_viewW hL (hw.lchildOK x _ hv u (by simp [ENodeView.lchildren])).1
  · have hs := (hw.lschildOK x _ hv us (by simp [ENodeView.lschildren])).1
    obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨xs, hxs⟩ := denoteLs_of_viewW hLs hvs
    exact ⟨xs, by simp only [denoteLs, hvs]; exact hxs⟩
  · obtain ⟨-, d, -, hd, -⟩ := hi.hit c ci hf
    obtain ⟨y, hy⟩ := denoteCI_cv hd
    exact denoteCV_lps hy
  · obtain ⟨-, pt, -, hpt, -⟩ := hi.tblHit c tbl hf
    obtain ⟨ks, hks⟩ := denoteProjTable_lps hpt
    exact ⟨ks, denoteNList_mapM hks⟩
  · obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp hus
    obtain ⟨xs, hxs⟩ := denoteLs_of_viewW hLs hvs
    exact ⟨xs, by simp only [denoteLs, hvs]; exact hxs⟩
  · obtain ⟨-, d, -, hd, -⟩ := hi.hit c _ hf
    simp only [ConRon.Arena.Frontend.denoteCI] at hd
    cases h2 : ConRon.Arena.Frontend.denoteRules a.store rules with
    | none => rw [h2] at hd; split at hd <;> simp_all
    | some ys => exact denoteRules_mem h2 r hr lvls pins hfi u hu
  · obtain ⟨-, d, -, hd, -⟩ := hi.hit c _ hf
    simp only [ConRon.Arena.Frontend.denoteCI] at hd
    cases h2 : ConRon.Arena.Frontend.denoteRules a.store rules with
    | none => rw [h2] at hd; split at hd <;> simp_all
    | some ys => exact denoteRules_memL h2 r hr lvls hfi u hu

/-- **The memory's half of `TwinOK` across a leaf** (the twin unchanged). -/
theorem TwinMem.leaf {dn : NIdx → Option ConLeche.Name} {m m' : Mem} {a : AState}
    (h : TwinMem dn m a) (hf : MemFrame leafA leafC m m') : TwinMem dn m' a :=
  ⟨by rw [hf.size]; exact h.erec, by rw [hf.size]; exact h.spn, by rw [hf.size]; exact h.bstk,
    h.memos.frame hf leafA_memo leafC_memo leafA_walk leafC_walk leafA_lp leafC_lp leafA_hb leafC_hb,
    h.dnN⟩

theorem pinW_leafAt {m m' : Mem} (hf : MemFrame leafA leafC m m') (i : Nat) : pinW m' i = pinW m i := by
  simp only [pinW, hf.arr PINS leafA_pins (by decide)]

/-- **`byte_op_env_fail` never returns**; its errors are the decline's class or class `0`. -/
theorem byteOpEnvFailE_err {p : Prog} {n : Nat} {m : Mem} {c : Word} :
    ∀ x, byteOpEnvFailE p n m c = x → ∃ e, x = .error e ∧ (e.cls = 0 ∨ e.cls = 2) := by
  intro x hx
  subst hx
  rcases n with _ | n
  · exact ⟨_, rfl, .inl rfl⟩
  simp only [byteOpEnvFailE, byteOpEnvFailE.k_pin_at]
  rcases callW p n "pin_at" [64] m with _ | ⟨r₁, m₁⟩
  · exact ⟨_, rfl, .inl rfl⟩
  simp only [liftE_some, byteOpEnvFailE.k_pin_at_2]
  rcases callW p n "pin_at" [65] m₁ with _ | ⟨r₂, m₂⟩
  · exact ⟨_, rfl, .inl rfl⟩
  simp only [liftE_some]
  split
  · exact ⟨_, rfl, .inr rfl⟩
  split <;> exact ⟨_, rfl, .inr rfl⟩

/-- **The twin's three-way decline fails at the decline's class** (`byteOpEnvFail`,
`checkByteOpEqs`' failure arm): the two pins read, then a `notImplemented` failure. -/
theorem decline3_claim {m : Mem} {a : AState} (hP : PinsFull m a.pins) (c : NIdx)
    (s₁ s₂ s₃ : String) {e : Err} (he : e.cls = 0 ∨ e.cls = 2) :
    ErrClaim (do
      let sz ← pinAt 64
      let gt ← pinAt 65
      if c == sz then fail (.notImplemented s₁)
      else if c == gt then fail (.notImplemented s₂)
      else fail (.notImplemented s₃) : AM Unit) a e := by
  intro hk
  have h2 : e.cls = 2 := he.resolve_left hk
  simp only [StateT.run_bind, pinAt_runLit hP 64 (by decide) (by decide),
    pinAt_runLit hP 65 (by decide) (by decide), except_ok_bind]
  split
  · exact ⟨_, rfl, h2.symm⟩
  split <;> exact ⟨_, rfl, h2.symm⟩

/-- **`check_byte_op_eqs`' failure arm never returns**; its errors are the decline's class or
class `0`. -/
theorem cboEqsE_decline {p : Prog} {n : Nat} {c : Word} (o : Option (List Word × Mem)) :
    ∃ e, cboEqsE.k_pin_at p n c (liftE o) = .error e ∧ (e.cls = 0 ∨ e.cls = 2) := by
  rcases o with _ | ⟨r₁, m₁⟩
  · exact ⟨_, rfl, .inl rfl⟩
  simp only [liftE_some, cboEqsE.k_pin_at, cboEqsE.k_pin_at_2]
  rcases callW p n "pin_at" [65] m₁ with _ | ⟨r₂, m₂⟩
  · exact ⟨_, rfl, .inl rfl⟩
  simp only [liftE_some]
  split
  · exact ⟨_, rfl, .inr rfl⟩
  split <;> exact ⟨_, rfl, .inr rfl⟩

section gate
variable {p : Prog} {dn : NIdx → Option ConLeche.Name}

local notation "V" => ConLeche.CheckMode.verified

/-- What the recurrences' certification gives besides the twin's run (from `m`, `a`): `StageC`
after, the growth, `Ext` of the twin's store, the pins unchanged. -/
structure CboEqsPost (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv)
    (env : ConLeche.Env) (m m' : Mem) (a a' : AState) : Prop where
  stage : StageC dn vis fe env m' a'
  grow : IWGrow m m'
  ext : Ext a.store a'.store
  pins : a'.pins = a.pins

/-- **`check_byte_op_eqs` refines `checkByteOpEqs` under `StageC`, both outcomes** (con-ron's
`checkByteOpEqs_bridge`): the recurrences and their substitution (leaves, con-ron's
`byteOpEquations_spec`, `substConst0Pairs_run`), the certificate at depth 3 (`cert_ref`); a failed
certificate is the twin's `notImplemented`. -/
theorem cboEqs_ref (hN : ByteGateProg p) (hq : KnotStageProg p) (hcl : LeafClosed p)
    {vis n v : Word} {fe : IFEnv} {env env2 : ConLeche.Env} {nm : ConLeche.Name}
    {cv' : ConLeche.ConstantVal} {v' : ConLeche.Expr} {hint' : ConLeche.ReducibilityHint} (k : Nat)
    (hk : k ≤ 2 ^ 62) {m : Mem} {a : AState} (hn : H n) (hv : H v) (hC : StageC dn vis fe env m a)
    (henv : ConLeche.EnvWF env) (henv2 : ConLeche.EnvWF env2)
    (hfind : env2.find? nm = some (.defnInfo cv' v' hint'))
    (hnm : denoteN a.store.ns (decI n) = some nm) (hvd : denoteE a.store (decE v) = some v') :
    RefE (CoreStubsE p) (cboEqsE p k m vis n v) (checkByteOpEqs V fe (decI n) (decE v)) a
      (fun r _ a' => CboEqsPost dn vis fe env m r.2 a a') := by
  cases k with
  | zero => rw [cboEqsE.eq_1]; exact RefE.of_cls0 (by simp)
  | succ k =>
  have hk' : k ≤ 2 ^ 62 := by omega
  rw [cboEqsE.eq_2]
  simp only [checkByteOpEqs]
  -- the equations
  refine RefE.bindLift (fun _ => rfl) fun r5 m5 h5 => ?_
  obtain ⟨x5, a5, hrun5, hS5, hg5, hd5⟩ := byteOpEquations_ref hN.toByteEqProg 0 n k m a r5 m5
    ⟨hC.stage, by decide, hn⟩ h5
  have hrun5' : (byteOpEquations 0 (decI n)).run a = .ok (x5, a5) := hrun5
  refine ⟨_, _, hrun5', ?_⟩
  dsimp only [cboEqsE.k_byte_op_equations]
  obtain ⟨hck5, hx5, hp5, hdeq⟩ := ConRon.Bridge.AM.of_run (P := fun t => t = a) rfl hrun5'
    (ConRon.Bridge.Core.byteOpEquations_spec a 0 (decI n) nm hC.check hnm)
  have hC5 := StageC.of_frame hC hS5 hck5 (callW_leafFrame hcl hN.eqsLeaf h5) hx5
  have hE5 := decEqRL_headD hd5
  -- their substitution
  refine RefE.bindLift (fun _ => rfl) fun r6 m6 h6 => ?_
  obtain ⟨x6, a6, hrun6, hS6, hg6, hd6⟩ := pairs_ref hN.toNatSubProg n v hn hv x5 (r5.headD 0)
    (r5.tail.headD 0) k m5 a5 r6 m6 hS5 hE5 (EqL.lt64 hE5 hS5.iw) h6
  obtain ⟨hst6, hx6, hc6, hp6, hdps⟩ := ConRon.Bridge.substConst0Pairs_run hck5.state hck5.pins
    (ConRon.Bridge.denoteN_ext hnm hx5) (ConRon.Bridge.denote_ext hvd hx5) hdeq hrun6
  have hC6 := StageC.of_frame hC5 hS6 (hck5.mono hst6 hx6 hc6 hp6)
    (callW_leafFrame hcl (leaf_mem _ (by decide)) h6) hx6
  have hE6 := decEqRL_headD hd6
  refine ⟨_, _, (hrun6 : (substConst0Pairs (decI n) (decE v) x5).run a5 = .ok (x6, a6)), ?_⟩
  dsimp only [cboEqsE.k_subst_const0_pairs]
  -- the certificate
  refine RefE.bindE (fun _ => rfl) id
    (cert_ref hq 3 _ _ x6 k hk' m6 a6 hC6.stageT hE6 (EqL.lt64 hE6 hS6.iw))
    fun ⟨r7, m7⟩ x7 a7 hrun7 hQ7 => ?_
  dsimp only at hQ7
  obtain ⟨hstep7, -⟩ := ConRon.Bridge.certifyEqs_bridge ConRon.Bridge.CoreSpec.of_core
    hC6.check henv hdps (ConRon.Bridge.byteOpEqs_wscoped henv2 hfind) hrun7
  have hC7 := L.Ind.StageC.of_T hQ7.stage hstep7.ok
  have hpost : CboEqsPost dn vis fe env m m7 a a7 :=
    ⟨hC7, ((hg5.trans hg6).trans hQ7.grow), (hx5.trans hx6).trans hstep7.ext,
      by rw [hstep7.pins, hp6, hp5]⟩
  dsimp only [cboEqsE.k_certify_eqs]
  by_cases h7 : r7 ≠ 0
  · rw [ite_eq_left h7]
    have hx : x7 = true := by
      have := hQ7.res.1; simp only [List.headD_cons] at this; rw [← this]; simpa using h7
    subst hx
    exact RefE.ret rfl hpost
  · rw [ite_eq_right h7]
    have hx : x7 = false := by
      have := hQ7.res.1; simp only [List.headD_cons] at this; rw [← this]; simpa using h7
    subst hx
    obtain ⟨e, he, hcls⟩ := cboEqsE_decline (p := p) (n := k) (c := n)
      (callW p k "pin_at" [64] m7)
    rw [he]
    intro _
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact decline3_claim (hC7.stage.check.pins.full hC7.flag) (decI n) _ _ _ hcls

/-- **`check_byte_op` refines `checkByteOp` under `StageC`, both outcomes** (con-ron's
`checkByteOp_bridge`): the own row read, the push, the reads at the pushed view under `StageT`
there (`checkByteOpAtFe2_core`, `TwinOK.of_parts`), the pop (`pushPop_stage`: the twin's popped
index, which answers as `fe`), then the tower (`byteOpTowerOk_call`) and the recurrences
(`cboEqs_ref`) at `vis`; the declines are the twin's `notImplemented`. -/
@[refines ConRon.Arena.checkByteOp]
theorem cbo_ref (hN : ByteGateProg p) (hq : KnotStageProg p) (hcl : LeafClosed p) {vis pw n : Word}
    {fe : IFEnv} {env env2 : ConLeche.Env} {nm : ConLeche.Name} {ci : IConstantInfo} (k : Nat)
    (hk : k ≤ 2 ^ 62) {m : Mem} {a : AState} (hn : H n) (hC : StageC dn vis fe env m a)
    (henv : ConLeche.EnvWF env) (hci : decCI (erecP m) pw.toNat = some ci)
    (hname : ci.name = decI n) (hok2 : StepOK env2 (fe.push ci) a)
    (hnm : denoteN a.store.ns (decI n) = some nm) :
    RefE (CoreStubsE p) (cboE p k m vis pw n) (checkByteOp V fe ci (decI n)) a
      (fun v fe' a' => SnpPost dn vis fe env m v.2 v.1 fe' a a') := by
  cases k with
  | zero => rw [cboE.eq_1]; exact RefE.of_cls0 (by simp)
  | succ k =>
  have hk' : k ≤ 2 ^ 62 := by omega
  rw [cboE.eq_2]
  have hM := hN.toMasterProg
  have hsv := ConRon.Bridge.IFEnv.sameView_popTemp fe ci
  simp only [checkByteOp]
  -- the own row the push displaces
  refine RefE.onlySim (fun _ => rfl) (fun _ _ h => h) fun r1 m1 h1 => ?_
  obtain ⟨s1, hs1, hm1, -, hr1⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (envRowGet_spec p hM.lEnvRowGet k _ n) h1
  have hm1' : m1 = m := by rw [← hs1, hm1]
  subst hm1'
  rw [cboE.k_env_row_get.arm1, hr1]
  simp only [List.headD_cons, List.tail_cons]
  -- the push
  refine RefE.onlySim (fun _ => rfl) (fun _ _ h => h) fun r2 m2 h2 => ?_
  rw [cboE.k_env_push.arm1]
  obtain ⟨hS2, hg2⟩ := envPush_stage hN.ef h2 hC.stage hci
  have hf2 := callW_leafFrame hcl (leaf_mem _ (by decide)) h2
  have hT2 : StageT dn (r2.headD 0) (fe.push ci) m2 a :=
    ⟨hS2, TwinOK.of_parts hC.check hok2.ienv (hC.mem.leaf hf2), by rw [pinW_leafAt hf2]; exact hC.flag⟩
  -- the reads at the pushed view
  refine RefE.bindSim (fun _ => rfl) (StageT.sim_byte hN.cl (by decide) hT2
    fun _ _ _ hS h => checkByteOpAtFe2_core hN hS hn h)
    fun r3 x3 m3 a3 hc3 hrun3 ⟨hT3, hg3, hfr3, hx3, hrw3⟩ => ?_
  rw [cboE.k_check_byte_op_at_fe2.arm1]
  -- the pop
  refine RefE.onlySim (fun _ => rfl) (fun _ _ h => h) fun r4 m4 h4 => ?_
  rw [cboE.k_env_pop_temp.arm1]
  obtain ⟨hS4, hg4, hr4⟩ := pushPop_stage hN.ef hN.pop hC.stage hci hname hn h2 hT3.stage
    (hg2.trans hg3) hfr3.byte_ownC h4
  have hf4 := callW_leafFrame hcl (leaf_mem _ (by decide)) h4
  -- the flags set back
  refine RefE.onlySim (fun _ => rfl) (fun _ _ h => h) fun r45 m45 h45 => ?_
  obtain ⟨hS45, hg45, -⟩ := setFlags_stage hN.ef hS4 hC.stage.check.env.natLit
    hC.stage.check.env.strLit h45
  have hf45 := callW_leafFrame hcl (leaf_mem _ (by decide)) h45
  have hP3 : PinsFull m3 a3.pins := hT3.stage.check.pins.full hT3.flag
  rw [hname] at hS45 hsv
  cases x3 with
  | none =>
    have hf0 : r3.headD 0 = 0 := by
      unfold decOE at hx3; split at hx3
      · assumption
      · cases hx3
    rw [cboE.k_env_set_flags.arm1 (hc1 := hf0)]
    obtain ⟨e, he, hcls⟩ := byteOpEnvFailE_err (p := p) (n := k) (m := m45) (c := n) _ rfl
    rw [he]
    exact fun _ => ErrClaim.bind_left (decline3_claim hP3 (decI n) _ _ _ hcls)
  | some v =>
    have hf0 : r3.headD 0 ≠ 0 := by
      intro h0; unfold decOE at hx3; rw [ite_eq_left h0] at hx3; cases hx3
    have hv3 : decE (r3.tail.headD 0) = v := by
      unfold decOE at hx3; rw [ite_eq_right hf0] at hx3; exact Option.some.inj hx3
    rw [cboE.k_env_set_flags.arm2 (hc1 := hf0)]
    dsimp only
    obtain ⟨hck1, hx1, hp1, -, cv', v', hint', hfindP, hv1⟩ :=
      ConRon.Bridge.checkByteOpAtFe2_bridge hC.check hok2 hnm hrun3
    have hck4 : CheckOK false env
        (((fe.push ci).popTemp (decI n) fe.idx[decI n]?).setFlags fe.natLit fe.strLit) a3 :=
      hck1.congr_find hsv.find hsv.tbls hsv.base (hsv.flags hC.check.ienv.flags)
    have hC45 : StageC dn vis
        (((fe.push ci).popTemp (decI n) fe.idx[decI n]?).setFlags fe.natLit fe.strLit) env m45 a3 :=
      ⟨hr4 ▸ hS45, hck4, (hT3.twin.mem.leaf hf4).leaf hf45,
        by rw [pinW_leafAt hf45, pinW_leafAt hf4]; exact hT3.flag⟩
    have hnm3 := ConRon.Bridge.denoteN_ext hnm hx1
    unfold cboE.j1
    rw [hr4]
    -- the tower
    refine RefE.bindSim (fun _ => rfl) (StageT.sim_byte hN.cl (by decide) hC45.stageT
      fun _ _ _ hS h => byteOpTowerOk_call hN.toByteTowerProg hS hn h)
      fun r5 x5 m5 a5 _ hrun5 ⟨hT5, hg5, _, hx5, _⟩ => ?_
    obtain ⟨hckT, hxT, hpT, -⟩ := ConRon.Bridge.AM.of_run (P := fun t => t = a3) rfl hrun5
      (ConRon.Bridge.Core.byteOpTowerOk_spec a3 (decI n) nm hck4 hnm3)
    have hC5 := L.Ind.StageC.of_T hT5 hckT
    by_cases t0 : r5.headD 0 = 0
    · rw [cboE.k_byte_op_tower_ok.arm1 (hc1 := t0)]
      have hb : x5 = false := by rw [← hx5]; unfold decBool; rw [t0]; rfl
      subst hb
      simp only [Bool.not_false, ↓reduceIte]
      obtain ⟨e, he, hcls⟩ := byteOpEnvFailE_err (p := p) (n := k) (m := m5) (c := n) _ rfl
      rw [he]
      exact fun _ => ErrClaim.bind_left
        (decline3_claim (hT5.stage.check.pins.full hT5.flag) (decI n) _ _ _ hcls)
    rw [cboE.k_byte_op_tower_ok.arm2 (hc1 := t0)]
    have hb : x5 = true := by rw [← hx5]; unfold decBool; simpa using t0
    subst hb
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    unfold cboE.j2
    subst hv3
    -- the recurrences
    refine RefE.bindE (fun _ => rfl) id (cboEqs_ref hN hq hcl k hk' hn hrw3.2 hC5 henv hok2.envWF
      hfindP (ConRon.Bridge.denoteN_ext hnm3 hxT) (ConRon.Bridge.denote_ext hv1 hxT))
      fun ⟨z, m6⟩ u a6 _ hQ6 => ?_
    exact RefE.ret rfl ⟨hQ6.stage, ((((hg2.trans hg3).trans hg4).trans hg45).trans hg5).trans hQ6.grow,
      (hx1.trans hxT).trans hQ6.ext, rfl, hsv, by rw [hQ6.pins, hpT, hp1]⟩

end gate

end L.Arena
