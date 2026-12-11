module

public import ConAgua.Arena.DeclByteTower
public import ConAgua.Arena.DeclNatGateT
import ConAgua.Arena.StageC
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

end L.Arena
