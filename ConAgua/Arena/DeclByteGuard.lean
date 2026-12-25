module

public import ConAgua.Arena.DeclByteSpec
public import ConAgua.Arena.StrLitChar
public import ConAgua.Arena.StrLitList
public import ConAgua.Arena.IndTwin
import ConAgua.Arena.DefEqMid
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import Std.WP.Triple.SpecLemmas
import all ConAgua.Arena.DeclArmsByte

@[expose] public section

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Arena

open L.Ind

/-! ## The byte array operations' write set -/

/-- The call closure, in the checker's program, of the byte array operations' reads at the pushed
view (`check_byte_op_at_fe2`), the literal's support (`byte_lit_supported`) and the towers
(`byte_op_tower_ok`, `char_tower_ok`). -/
def byteFns : List FnName :=
  ["app_find", "app_of_const", "app_push", "array_mk_ty_ok", "array_ty_ok", "arrow_consts",
   "base_row_get", "bit_vec_fin_ok", "bvar_find", "bvar_push", "byte_array_mk_ty_ok",
   "byte_array_supported", "byte_array_supported_rest", "byte_array_ty_ok", "byte_field_ok",
   "byte_lit_supported", "byte_op_guard", "byte_op_guard_of_nat", "byte_op_stored_ok",
   "byte_op_tower_ok", "byte_op_ty", "byte_tower_ok", "char_tower_ok", "check_byte_op_at_fe2",
   "const_e", "const_find", "const_push", "defn_lp_free_ty_is", "der_b", "e_view", "env_find",
   "env_row_get", "field_body_ok", "find_proj", "find_table", "forall_find", "forall_push",
   "former_res_sort", "intern_app", "intern_bvar", "intern_const", "intern_forall", "intern_ls",
   "intern_param", "intern_sort", "intern_succ", "lh_push", "limbs_eq", "list_cons_ty_ok",
   "list_nil_ty_ok", "list_ty_ok", "lit_hash", "ls_find", "ls_match", "ls_push", "lv_always_zero",
   "lv_node", "lv_zero", "mk_app", "mk_forall", "nat_ind_ok", "nat_lit_supported", "nat_succ_ok",
   "nat_zero_ok", "param_find", "param_push", "pi_result", "pin_at", "pin_word", "raw_table",
   "sort_find", "sort_push", "str_cv", "str_ls1", "str_param_sort", "struct_type_valued",
   "succ_find", "succ_push", "tbl_base_get", "tbl_own_get", "uint8_of_nat_ty_ok", "uint8_ty_ok"]

/-- The arrays `byteFns` may write: a core function's (`coreStageA`: not the pools, the pins, the
stage memos), but the own layer's row arrays. -/
def byteA : List TieredArray := coreStageA.filter fun b => b.arr < 140 ∨ 142 < b.arr

/-- The `CTL` words `byteFns` may write: a core function's, but the stamp (`CTL[133]`). -/
def byteC : List Word := coreStageC.filter fun x => x ≠ 133

/-- **The program hypothesis**: the byte array operations' closure writes only `byteA`, `byteC`. -/
def ByteClosed (p : Prog) : Prop := closedA p byteA byteC byteFns = true

theorem callW_byteFrame {p : Prog} (hcl : ByteClosed p) {f : FnName} (hf : f ∈ byteFns) {n : Nat}
    {args : List Word} {m m' : Mem} {r : List Word} (h : callW p n f args m = some (r, m')) :
    MemFrame byteA byteC m m' :=
  (run_memFrame hcl hf (run_of_callW h)).1

theorem byteA_pins : (PINS : TieredArray) ∉ byteA := fun h => coreStageA_pins (List.mem_filter.mp h).1

/-- A frame of `byteFns` keeps the pin table. -/
theorem MemFrame.byte_pins {m m' : Mem} (hf : MemFrame byteA byteC m m') :
    m'.arr64 PINS = m.arr64 PINS :=
  hf.arr PINS byteA_pins (by decide)

theorem byteA_not {b : TieredArray} (h : b ∉ coreStageA) : b ∉ byteA :=
  fun h' => h (List.mem_filter.mp h').1
theorem byteC_not {x : Word} (h : x ∉ coreStageC) : x ∉ byteC :=
  fun h' => h (List.mem_filter.mp h').1

/-- A frame of `byteFns` keeps `IWOK` and grows the pools. -/
theorem MemFrame.byte_iw {m m' : Mem} (hf : MemFrame byteA byteC m m') (hI : IWOK m) :
    IWOK m' ∧ IWGrow m m' :=
  iwKeep hf ⟨byteA_not coreStageA_iw, byteA_not coreStageA_erec, byteA_not coreStageA_erec1⟩
    ⟨byteC_not coreStageC_129, byteC_not coreStageC_130, byteC_not coreStageC_200⟩ hI

/-- **A call of `byteFns` refining its twin under `CoreS` is a `Sim` under `StageT`**: `StageT`
after, the pools grown, the frame (as `StageT.sim_core` for the core's entry points). -/
theorem StageT.sim_byte {α : Type} [Inhabited α] {p : Prog} (hcl : ByteClosed p) {f : FnName}
    (hf : f ∈ byteFns) {n : Nat} {args : List Word} {T : AM α} {dec : List Word → α}
    {ok : List Word → Prop} {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv} {m : Mem}
    {a : AState} (hS : StageT dn vis fe m a)
    (hspec : ∀ (M : ModeMaps) (r : List Word) (m' : Mem), CoreS dn m a vis fe M 0 →
      callW p n f args m = some (r, m') → CoreRef T a dec dn m vis fe M 0 r m' ok) :
    Sim (callW p n f args m) T a (fun r x m' a' => StageT dn vis fe m' a' ∧ IWGrow m m' ∧
      MemFrame byteA byteC m m' ∧ dec r = x ∧ ok r) := by
  intro r m' e
  obtain ⟨M, hC⟩ := hS.core
  obtain ⟨hok, ⟨M', hC', -, -⟩, hres, hrh⟩ := hspec M r m' hC e
  have hfr := callW_byteFrame hcl hf e
  obtain ⟨hI, hG⟩ := hfr.byte_iw hS.stage.iw
  obtain ⟨hCR, hT⟩ := hC'.checkR
  exact ⟨_, _, L.Arena.AM.run_of_ok _ _ hok, ⟨⟨hCR, hI⟩, hT, by
    simp only [pinW, hfr.byte_pins]; exact hS.flag⟩, hG, hfr, hres.symm, hrh⟩

/-- **A pin read answers the same at two states whose pin tables agree.** -/
theorem pinAt_same {m m' : Mem} {a a' : AState} (h : PinsFull m a.pins) (h' : PinsFull m' a'.pins)
    (hP : m'.arr64 PINS = m.arr64 PINS) {i : Nat} (hi : i < 48 ∨ (49 ≤ i ∧ i < 63)) {x : NIdx}
    (hx : (pinAt i).run a = .ok (x, a)) : (pinAt i).run a' = .ok (x, a') := by
  rcases hi with hi | ⟨hi1, hi2⟩
  · rw [pinAt_run h i hi, Except.ok.injEq, Prod.mk.injEq] at hx
    rw [pinAt_run h' i hi, ← hx.1]; simp only [pinW, hP]
  · rw [pinAt_runLit h i hi1 hi2, Except.ok.injEq, Prod.mk.injEq] at hx
    rw [pinAt_runLit h' i hi1 hi2, ← hx.1]; simp only [pinW, hP]

/-- The lookups of the guards' proofs: `byte_op_stored_ok`'s, the literal gates' (`StrLitProg`),
the guards. -/
structure ByteGuardProg (p : Prog) : Prop extends ByteStoredProg p, StrLitProg p where
  lBASRest : p.lookup "byte_array_supported_rest" = some byteArraySupportedRest
  lBAS : p.lookup "byte_array_supported" = some byteArraySupportedL
  lBLS : p.lookup "byte_lit_supported" = some byteLitSupportedL
  lBOGNat : p.lookup "byte_op_guard_of_nat" = some byteOpGuardOfNat
  lBOG : p.lookup "byte_op_guard" = some byteOpGuardL
  cl : ByteClosed p

/-- The twin's last four tests of `byteArraySupported` (`UInt8`, `List`, `List.nil`, `List.cons`;
the Rust's `byte_array_supported_rest`). -/
def byteArraySupportedRestT (fe : IFEnv) : AM Bool := do
  let un ← pinUInt8
  if !(← uint8TyOk (fe.find? un)) then pure false else do
    let ln ← pinList
    if !(← listTyOk (fe.find? ln)) then pure false else do
      let nn ← pinListNil
      if !(← listNilTyOk (fe.find? nn)) then pure false else do
        let cn ← pinListCons
        listConsTyOk (fe.find? cn)

/-- The twin's `UInt8.ofNat` arm of `byteOpGuard`, at its pinned `BitVec` and `Fin`. -/
def byteOpGuardOfNatT (fe : IFEnv) (bv fi : NIdx) : AM Bool := do
  if !(← natLitSupported fe) then pure false else do
    let un ← pinUInt8
    let u ← uint8TyOk (fe.find? un)
    let mo ← natModName
    pure (u && (fe.find? bv).isSome && (fe.find? fi).isSome && (fe.find? mo).isSome)

/-- **`byte_array_supported_rest` is its model** (generated). -/
l_model byteArraySupportedRest_specW (p : Prog)
  (hp : p.lookup "byte_array_supported_rest" = some byteArraySupportedRest)
  fns [hp ↦ byteArraySupportedRestW list]
  specs [callW_spec p n "pin_at", callW_spec p n "env_find", callW_spec p n "uint8_ty_ok",
    callW_spec p n "list_ty_ok", callW_spec p n "list_nil_ty_ok", callW_spec p n "list_cons_ty_ok"]
  grind [arena_grind] bind ntBW

/-- **`byte_array_supported` is its model** (generated). -/
l_model byteArraySupported_specW (p : Prog)
  (hp : p.lookup "byte_array_supported" = some byteArraySupportedL)
  fns [hp ↦ byteArraySupportedW list]
  specs [callW_spec p n "nat_lit_supported", callW_spec p n "pin_at", callW_spec p n "env_find",
    callW_spec p n "byte_array_ty_ok", callW_spec p n "byte_array_mk_ty_ok",
    callW_spec p n "array_ty_ok", callW_spec p n "array_mk_ty_ok",
    callW_spec p n "byte_array_supported_rest"]
  grind [arena_grind] bind ntBW

/-- **`byte_lit_supported` is its model** (generated). -/
l_model byteLitSupported_specW (p : Prog)
  (hp : p.lookup "byte_lit_supported" = some byteLitSupportedL)
  fns [hp ↦ byteLitSupportedW list]
  specs [callW_spec p n "byte_array_supported", callW_spec p n "pin_at", callW_spec p n "env_find",
    callW_spec p n "uint8_of_nat_ty_ok"]
  grind [arena_grind] bind ntBW

/-- **`byte_op_guard_of_nat` is its model** (generated). -/
l_model byteOpGuardOfNat_specW (p : Prog)
  (hp : p.lookup "byte_op_guard_of_nat" = some byteOpGuardOfNat)
  fns [hp ↦ byteOpGuardOfNatW list]
  specs [callW_spec p n "nat_lit_supported", callW_spec p n "pin_at", callW_spec p n "env_find",
    callW_spec p n "uint8_ty_ok"]
  grind [arena_grind] bind ntBW

/-- **`byte_op_guard` is its model** (generated). -/
l_model byteOpGuard_specW (p : Prog)
  (hp : p.lookup "byte_op_guard" = some byteOpGuardL)
  fns [hp ↦ byteOpGuardW list]
  specs [callW_spec p n "byte_array_supported", callW_spec p n "pin_at", callW_spec p n "env_find",
    callW_spec p n "byte_op_guard_of_nat"]
  grind [arena_grind] bind ntBW


section steps
variable {p : Prog} (hp : StrLitProg p) {n : Nat} {dn : NIdx → Option ConLeche.Name} {m m' : Mem}
  {a : AState} {vis : Word} {fe : IFEnv} {M : ModeMaps} {eb : Word} {r : List Word}
include hp

/-- **A pinned name's lookup and its gate**: `pin_at(i)`, `env_find`, then the gate `G` on the
found pair, as the twin's `T (fe.find? x)` (`hG`: the gate's refinement on any found pair of the
view). -/
theorem gate_find {G : FnName} {T : Option IConstantInfo → AM Bool} {β : Type} [Inhabited β]
    {g : Bool → AM β} {dec : List Word → β} {ok : List Word → Prop}
    {body : List Word → Mem → Option (List Word × Mem)} (hS : CoreS dn m a vis fe M eb) (i : Word)
    (hW : ntBW (callW p n "pin_at" [i] m) (fun ρ₁ μ₁ =>
      ntBW (callW p n "env_find" [ρ₁.headD 0, vis] μ₁) fun ρ₂ μ₂ =>
        ntBW (callW p n G [ρ₂.headD 0, ρ₂.tail.headD 0] μ₂) body) = some (r, m'))
    (hG : ∀ f q r₃ m₃, (f ≠ 0 → ∃ ci, decCI (erecP m) q.toNat = some ci) →
      (∀ ci, envFound m f q = some ci →
        ∃ ks, ci.toConstantVal.levelParams.mapM (denoteN a.store.ns) = some ks) →
      callW p n G [f, q] m = some (r₃, m₃) →
      CoreRef (T (envFound m f q)) a decBool dn m vis fe M eb r₃ m₃)
    (hR : ∀ r₃ m₃ a₃ M', (∃ f q, callW p n G [f, q] m = some (r₃, m₃)) →
      CoreS dn m₃ a₃ vis fe M' eb → ResH r₃ → body r₃ m₃ = some (r, m') →
      CoreRef (g (decBool r₃)) a₃ dec dn m₃ vis fe M' eb r m' ok) :
    CoreRef (pinAt i.toNat >>= fun x => T (fe.find? x) >>= g) a dec dn m vis fe M eb r m' ok := by
  rcases h1 : callW p n "pin_at" [i] m with _ | ⟨r₁, m₁⟩
  · rw [h1] at hW; cases hW
  rw [h1, bW_some] at hW
  obtain ⟨s', rfl, hm, -, hpw, -⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (pinAt_refines p hp.pinAt n _ a ⟨fun _ => hS.pins.toPinsFull⟩ i) h1
  simp only at hm
  subst hm
  refine pin_stepAny p hp hS h1 ?_
  rcases h2 : callW p n "env_find" [r₁.headD 0, vis] s'.mem with _ | ⟨r₂, m₂⟩
  · rw [h2] at hW; cases hW
  rw [h2, bW_some] at hW
  obtain ⟨rfl, hfind, hdec⟩ := callW_envFind p hp.toWhnfDeltaProg' n ⟨s'.mem, Locals.init []⟩
    vis (r₁.headD 0) hS.env hpw r₂ m₂ h2
  rcases h3 : callW p n G [r₂.headD 0, r₂.tail.headD 0] s'.mem with _ | ⟨r₃, m₃⟩
  · rw [h3] at hW; cases hW
  rw [h3, bW_some] at hW
  have hl : ∀ ci, envFound s'.mem (r₂.headD 0) (r₂.tail.headD 0) = some ci →
      ∃ ks, ci.toConstantVal.levelParams.mapM (denoteN a.store.ns) = some ks := by
    intro ci hci; rw [← hfind] at hci; exact hS.den.constLps _ ci hci
  rw [hfind]
  have hG3 := hG _ _ r₃ m₃ hdec hl h3
  exact coreRef_bind hG3 fun M' hS3 => hR r₃ m₃ _ M' ⟨_, _, h3⟩ hS3 hG3.resOk hW

omit hp in
/-- **A failed test answers `false`, a passed one runs the rest** (`if ok == 0 { return 0 }`). -/
theorem and_step {K : Option (List Word × Mem)} {R : AM Bool} {r₃ : List Word}
    (hS : CoreS dn m a vis fe M eb) (hW : (if r₃.headD 0 = 0 then some ([0], m) else K) = some (r, m'))
    (hR : K = some (r, m') → CoreRef R a decBool dn m vis fe M eb r m') :
    CoreRef (if !(decBool r₃) then pure false else R) a decBool dn m vis fe M eb r m' := by
  by_cases h0 : r₃.headD 0 = 0
  · rw [ite_eq_left h0, Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    have hb : decBool r₃ = false := by unfold decBool; rw [h0]; rfl
    rw [hb]
    exact coreRef_ret hS (by simp [decBool]) (by unfold ResH HW; decide)
  · rw [ite_eq_right h0] at hW
    have hb : decBool r₃ = true := by unfold decBool; simpa using h0
    rw [hb]
    exact hR hW

omit hp in
/-- **The last test's answer is the result** (`ok := call …; return ok`). -/
theorem ret_answer {r₃ : List Word} (hS : CoreS dn m a vis fe M eb) (hr : ResH r₃)
    (hW : some ([r₃.headD 0], m) = some (r, m')) :
    CoreRef (pure (decBool r₃)) a decBool dn m vis fe M eb r m' := by
  rw [Option.some.injEq, Prod.mk.injEq] at hW
  obtain ⟨rfl, rfl⟩ := hW
  exact coreRef_ret hS (by simp [decBool]) hr

/-- **The chain's last test**: its gate's answer is the result. -/
theorem gate_last {G : FnName} {T : Option IConstantInfo → AM Bool} (hS : CoreS dn m a vis fe M eb)
    (i : Word)
    (hW : ntBW (callW p n "pin_at" [i] m) (fun ρ₁ μ₁ =>
      ntBW (callW p n "env_find" [ρ₁.headD 0, vis] μ₁) fun ρ₂ μ₂ =>
        ntBW (callW p n G [ρ₂.headD 0, ρ₂.tail.headD 0] μ₂) fun ρ₃ μ₃ =>
          some ([ρ₃.headD 0], μ₃)) = some (r, m'))
    (hG : ∀ f q r₃ m₃, (f ≠ 0 → ∃ ci, decCI (erecP m) q.toNat = some ci) →
      (∀ ci, envFound m f q = some ci →
        ∃ ks, ci.toConstantVal.levelParams.mapM (denoteN a.store.ns) = some ks) →
      callW p n G [f, q] m = some (r₃, m₃) →
      CoreRef (T (envFound m f q)) a decBool dn m vis fe M eb r₃ m₃) :
    CoreRef (pinAt i.toNat >>= fun x => T (fe.find? x)) a decBool dn m vis fe M eb r m' := by
  have h := gate_find hp (g := pure) hS i hW hG fun _ _ _ _ _ hS₃ hr hW₃ => ret_answer hS₃ hr hW₃
  simpa only [bind_pure] using h

/-- **A pin read and its lookup** (`pin_at(i)`, `env_find`): no memory written, the pin's twin read,
the lookup's hit flag. -/
theorem pinFind (hS : CoreS dn m a vis fe M eb) {i : Word} {r₁ r₂ : List Word} {m₁ m₂ : Mem}
    (h1 : callW p n "pin_at" [i] m = some (r₁, m₁))
    (h2 : callW p n "env_find" [r₁.headD 0, vis] m₁ = some (r₂, m₂)) :
    m₁ = m ∧ m₂ = m ∧ (pinAt i.toNat).run a = .ok (decI (r₁.headD 0), a) ∧
      (r₂.headD 0 != 0) = (fe.find? (decI (r₁.headD 0))).isSome := by
  obtain ⟨s', rfl, hm, -, hpw, hrun⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (pinAt_refines p hp.pinAt n _ a ⟨fun _ => hS.pins.toPinsFull⟩ i) h1
  simp only at hm
  subst hm
  obtain ⟨rfl, hfind, hdec⟩ := callW_envFind p hp.toWhnfDeltaProg' n ⟨s'.mem, Locals.init []⟩
    vis (r₁.headD 0) hS.env hpw r₂ m₂ h2
  refine ⟨rfl, rfl, hrun, ?_⟩
  rw [hfind, envFound]
  by_cases h0 : r₂.headD 0 = 0
  · rw [ite_eq_left h0, h0]; rfl
  · obtain ⟨ci, hci⟩ := hdec h0
    rw [ite_eq_right h0, show decCI (erecP s'.mem) (r₂.tail.headD 0).toNat = some ci from hci]
    simpa using h0

omit hp in
/-- **A call whose answer is the result** (`r := call f(…); return r`). -/
theorem call_last {T : AM Bool} {f : FnName} {args : List Word}
    (hW : ntBW (callW p n f args m) (fun ρ μ => some ([ρ.headD 0], μ)) = some (r, m'))
    (hC : ∀ r₁ m₁, callW p n f args m = some (r₁, m₁) →
      CoreRef T a decBool dn m vis fe M eb r₁ m₁) :
    CoreRef T a decBool dn m vis fe M eb r m' := by
  rcases h1 : callW p n f args m with _ | ⟨r₁, m₁⟩
  · rw [h1] at hW; cases hW
  rw [h1, bW_some, Option.some.injEq, Prod.mk.injEq] at hW
  obtain ⟨rfl, rfl⟩ := hW
  obtain ⟨h1', h2, h3, h4⟩ := hC r₁ m₁ h1
  exact ⟨h1', h2, by rw [h3]; rfl, h4⟩

end steps

section calls
variable {p : Prog} (hp : ByteGuardProg p) {n : Nat} {dn : NIdx → Option ConLeche.Name} {m m' : Mem}
  {a : AState} {vis : Word} {fe : IFEnv} {M : ModeMaps} {eb : Word} {r : List Word}
include hp

/-- **`byte_array_supported_rest` refines `byteArraySupportedRestT`**, test by test. -/
theorem byteArraySupportedRest_call (hS : CoreS dn m a vis fe M eb)
    (h : callW p n "byte_array_supported_rest" [vis] m = some (r, m')) :
    CoreRef (byteArraySupportedRestT fe) a decBool dn m vis fe M eb r m' := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (byteArraySupportedRest_specW p hp.lBASRest (n + 1) _ vis) h
  change byteArraySupportedRestW p (n + 1) m vis = some (r, s'.mem) at hW
  generalize s'.mem = m' at hW ⊢
  have hL := hp.toStrLitProg
  rw [byteArraySupportedRestW.eq_2] at hW
  unfold byteArraySupportedRestT pinUInt8 pinList pinListNil pinListCons
  refine gate_find hL hS 56 hW (fun _ _ _ _ hd _ h3 => uint8TyOk_call p hL hS hd h3)
    fun r₃ m₃ a₃ M₃ _ hS₃ _ hW₃ => and_step hS₃ hW₃ fun hW₄ => ?_
  refine gate_find hL hS₃ 7 hW₄ (fun _ _ _ _ hd hl h3 => listTyOk_call p hL hS₃ hd hl h3)
    fun r₆ m₆ a₆ M₆ _ hS₆ _ hW₆ => and_step hS₆ hW₆ fun hW₇ => ?_
  refine gate_find hL hS₆ 8 hW₇ (fun _ _ _ _ hd hl h3 => listNilTyOk_call p hL hS₆ hd hl h3)
    fun r₉ m₉ a₉ M₉ _ hS₉ _ hW₉ => and_step hS₉ hW₉ fun hW₁₀ => ?_
  exact gate_last hL hS₉ 9 hW₁₀ fun _ _ _ _ hd hl h3 => listConsTyOk_call p hL hS₉ hd hl h3

/-- **`byte_array_supported` refines `byteArraySupported`**: the `Nat` literal's support, the four
array tests, then `byte_array_supported_rest`. -/
@[refines ConRon.Arena.byteArraySupported]
theorem byteArraySupported_call (hS : CoreS dn m a vis fe M eb)
    (h : callW p n "byte_array_supported" [vis] m = some (r, m')) :
    CoreRef (byteArraySupported fe) a decBool dn m vis fe M eb r m' := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (byteArraySupported_specW p hp.lBAS (n + 1) _ vis) h
  change byteArraySupportedW p (n + 1) m vis = some (r, s'.mem) at hW
  generalize s'.mem = m' at hW ⊢
  have hL := hp.toStrLitProg
  rw [byteArraySupportedW.eq_2] at hW
  unfold byteArraySupported pinByteArray pinByteArrayMk pinArray pinArrayMk
  rcases h1 : callW p n "nat_lit_supported" [vis] m with _ | ⟨r₁, m₁⟩
  · rw [h1] at hW; cases hW
  rw [h1, bW_some] at hW
  obtain ⟨s₁, rfl, -, hR₁⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (L.Arena.natLitSupported_refines p hL.toWhnfDeltaProg' n _ a dn vis fe M eb hS) h1
  refine coreRef_bind hR₁ fun M₁ hS₁ => and_step hS₁ hW fun hW₂ => ?_
  refine gate_find hL hS₁ 51 hW₂ (fun _ _ _ _ hd _ h3 => byteArrayTyOk_call p hL hS₁ hd h3)
    fun _ _ _ _ _ hS₄ _ hW₄ => and_step hS₄ hW₄ fun hW₅ => ?_
  refine gate_find hL hS₄ 53 hW₅ (fun _ _ _ _ hd _ h3 => byteArrayMkTyOk_call p hL hS₄ hd h3)
    fun _ _ _ _ _ hS₇ _ hW₇ => and_step hS₇ hW₇ fun hW₈ => ?_
  refine gate_find hL hS₇ 54 hW₈ (fun _ _ _ _ hd hl h3 => arrayTyOk_call p hL hS₇ hd hl h3)
    fun _ _ _ _ _ hS₁₀ _ hW₁₀ => and_step hS₁₀ hW₁₀ fun hW₁₁ => ?_
  refine gate_find hL hS₁₀ 55 hW₁₁ (fun _ _ _ _ hd hl h3 => arrayMkTyOk_call p hL hS₁₀ hd hl h3)
    fun _ _ _ _ _ hS₁₃ _ hW₁₃ => and_step hS₁₃ hW₁₃ fun hW₁₄ => ?_
  exact call_last hW₁₄ fun _ _ h14 => byteArraySupportedRest_call hp hS₁₃ h14

/-- **`byte_lit_supported` refines `byteLitSupported`**: `byte_array_supported`, then `UInt8.ofNat`
at its pinned type. -/
@[refines ConRon.Arena.byteLitSupported]
theorem byteLitSupported_call (hS : CoreS dn m a vis fe M eb)
    (h : callW p n "byte_lit_supported" [vis] m = some (r, m')) :
    CoreRef (byteLitSupported fe) a decBool dn m vis fe M eb r m' := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (byteLitSupported_specW p hp.lBLS (n + 1) _ vis) h
  change byteLitSupportedW p (n + 1) m vis = some (r, s'.mem) at hW
  generalize s'.mem = m' at hW ⊢
  have hL := hp.toStrLitProg
  rw [byteLitSupportedW.eq_2] at hW
  unfold byteLitSupported pinUInt8OfNat
  rcases h1 : callW p n "byte_array_supported" [vis] m with _ | ⟨r₁, m₁⟩
  · rw [h1] at hW; cases hW
  rw [h1, bW_some] at hW
  refine coreRef_bind (byteArraySupported_call hp hS h1) fun M₁ hS₁ => and_step hS₁ hW fun hW₂ => ?_
  exact gate_last hL hS₁ 57 hW₂ fun _ _ _ _ hd _ h3 => uint8OfNatTyOk_call p hL hS₁ hd h3

/-- **`byte_op_guard_of_nat` refines `byteOpGuard`'s `UInt8.ofNat` arm** at the twin's pinned
`BitVec`, `Fin` (read before the arm; L reads them after `UInt8`'s gate, at the same pin table). -/
theorem byteOpGuardOfNat_call (hS : CoreS dn m a vis fe M eb) {bv fi : NIdx}
    (hbv : (pinAt 58).run a = .ok (bv, a)) (hfi : (pinAt 59).run a = .ok (fi, a))
    (h : callW p n "byte_op_guard_of_nat" [vis] m = some (r, m')) :
    CoreRef (byteOpGuardOfNatT fe bv fi) a decBool dn m vis fe M eb r m' := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (byteOpGuardOfNat_specW p hp.lBOGNat (n + 1) _ vis) h
  change byteOpGuardOfNatW p (n + 1) m vis = some (r, s'.mem) at hW
  generalize s'.mem = m' at hW ⊢
  have hL := hp.toStrLitProg
  rw [byteOpGuardOfNatW.eq_2] at hW
  unfold byteOpGuardOfNatT pinUInt8
  rcases h1 : callW p n "nat_lit_supported" [vis] m with _ | ⟨r₁, m₁⟩
  · rw [h1] at hW; cases hW
  rw [h1, bW_some] at hW
  have hf1 := callW_byteFrame hp.cl (by decide) h1
  obtain ⟨s₁, rfl, -, hR₁⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (L.Arena.natLitSupported_refines p hL.toWhnfDeltaProg' n _ a dn vis fe M eb hS) h1
  refine coreRef_bind hR₁ fun M₁ hS₁ => and_step hS₁ hW fun hW₂ => ?_
  refine gate_find hL hS₁ 56 hW₂ (fun _ _ _ _ hd _ h3 => uint8TyOk_call p hL hS₁ hd h3)
    fun r₄ m₄ a₄ M₄ ⟨f₄, q₄, h₄⟩ hS₄ _ hW₄ => ?_
  have hP : m₄.arr64 PINS = m.arr64 PINS :=
    ((callW_byteFrame hp.cl (by decide) h₄).byte_pins).trans hf1.byte_pins
  have hbv4 := pinAt_same hS.pins.toPinsFull hS₄.pins.toPinsFull hP (by decide) hbv
  have hfi4 := pinAt_same hS.pins.toPinsFull hS₄.pins.toPinsFull hP (by decide) hfi
  have hmo : ∃ mo, (pinAt 21).run a₄ = .ok (mo, a₄) := ⟨_, pinAt_run hS₄.pins.toPinsFull 21 (by decide)⟩
  obtain ⟨mo, hmo⟩ := hmo
  have hT : ∀ u : Bool, (natModName >>= fun mo => (pure (u && (fe.find? bv).isSome &&
      (fe.find? fi).isSome && (fe.find? mo).isSome) : AM Bool)).run a₄ =
      (pure (u && (fe.find? bv).isSome && (fe.find? fi).isSome && (fe.find? mo).isSome) :
        AM Bool).run a₄ := by
    intro u; simp only [natModName, pinNatMod, PIN_NAT_MOD, StateT.run_bind, hmo, except_ok_bind]
  refine coreRef_congr (hT _) ?_
  by_cases h0 : r₄.headD 0 = 0
  · rw [ite_eq_left h0, Option.some.injEq, Prod.mk.injEq] at hW₄
    obtain ⟨rfl, rfl⟩ := hW₄
    have hb : decBool r₄ = false := by unfold decBool; rw [h0]; rfl
    exact coreRef_ret hS₄ (by rw [hb]; rfl) (by unfold ResH HW; decide)
  rw [ite_eq_right h0] at hW₄
  have hb : decBool r₄ = true := by unfold decBool; simpa using h0
  rw [hb]
  -- `BitVec`
  rcases h5 : callW p n "pin_at" [58] m₄ with _ | ⟨r₅, m₅⟩
  · rw [h5] at hW₄; cases hW₄
  rw [h5, bW_some] at hW₄
  rcases h6 : callW p n "env_find" [r₅.headD 0, vis] m₅ with _ | ⟨r₆, m₆⟩
  · rw [h6] at hW₄; cases hW₄
  rw [h6, bW_some] at hW₄
  obtain ⟨e5, e6, hr5, hb6⟩ := pinFind hL hS₄ h5 h6
  subst m₅ m₆
  rw [show ((58 : Word).toNat) = 58 from rfl, hbv4, Except.ok.injEq, Prod.mk.injEq] at hr5
  rw [← hr5.1] at hb6
  by_cases h6' : r₆.headD 0 = 0
  · rw [ite_eq_left h6', Option.some.injEq, Prod.mk.injEq] at hW₄
    obtain ⟨rfl, rfl⟩ := hW₄
    have : (fe.find? bv).isSome = false := by rw [← hb6, h6']; rfl
    exact coreRef_ret hS₄ (by rw [this]; rfl) (by unfold ResH HW; decide)
  rw [ite_eq_right h6'] at hW₄
  have hbv' : (fe.find? bv).isSome = true := by rw [← hb6]; simpa using h6'
  -- `Fin`
  rcases h7 : callW p n "pin_at" [59] m₄ with _ | ⟨r₇, m₇⟩
  · rw [h7] at hW₄; cases hW₄
  rw [h7, bW_some] at hW₄
  rcases h8 : callW p n "env_find" [r₇.headD 0, vis] m₇ with _ | ⟨r₈, m₈⟩
  · rw [h8] at hW₄; cases hW₄
  rw [h8, bW_some] at hW₄
  obtain ⟨e7, e8, hr7, hb8⟩ := pinFind hL hS₄ h7 h8
  subst m₇ m₈
  rw [show ((59 : Word).toNat) = 59 from rfl, hfi4, Except.ok.injEq, Prod.mk.injEq] at hr7
  rw [← hr7.1] at hb8
  by_cases h8' : r₈.headD 0 = 0
  · rw [ite_eq_left h8', Option.some.injEq, Prod.mk.injEq] at hW₄
    obtain ⟨rfl, rfl⟩ := hW₄
    have : (fe.find? fi).isSome = false := by rw [← hb8, h8']; rfl
    exact coreRef_ret hS₄ (by rw [hbv', this]; rfl) (by unfold ResH HW; decide)
  rw [ite_eq_right h8'] at hW₄
  have hfi' : (fe.find? fi).isSome = true := by rw [← hb8]; simpa using h8'
  -- `Nat.mod`
  rcases h9 : callW p n "pin_at" [21] m₄ with _ | ⟨r₉, m₉⟩
  · rw [h9] at hW₄; cases hW₄
  rw [h9, bW_some] at hW₄
  rcases h10 : callW p n "env_find" [r₉.headD 0, vis] m₉ with _ | ⟨r₁₀, m₁₀⟩
  · rw [h10] at hW₄; cases hW₄
  rw [h10, bW_some, Option.some.injEq, Prod.mk.injEq] at hW₄
  obtain ⟨rfl, rfl⟩ := hW₄
  obtain ⟨e9, e10, hr9, hb10⟩ := pinFind hL hS₄ h9 h10
  subst m₉ m₁₀
  rw [show ((21 : Word).toNat) = 21 from rfl, hmo, Except.ok.injEq, Prod.mk.injEq] at hr9
  rw [← hr9.1] at hb10
  refine coreRef_ret hS₄ ?_ ?_
  · rw [hbv', hfi', ← hb10]
    unfold decBool
    simp only [List.headD_cons]
    generalize r₁₀.headD 0 = w
    by_cases hw : w = 0 <;> simp [hw]
  · unfold ResH HW; split <;> decide

/-- **`byte_op_guard` refines `byteOpGuard`**: the two names compared, then `byte_array_supported`
(`ByteArray.size`), it and `BitVec`, `Fin` stored (`ByteArray.getAsNat!`), or
`byte_op_guard_of_nat`. -/
@[refines ConRon.Arena.byteOpGuard]
theorem byteOpGuard_call (hS : CoreS dn m a vis fe M eb) {c : Word} (hc : HW c)
    (h : callW p n "byte_op_guard" [vis, c] m = some (r, m')) :
    CoreRef (byteOpGuard fe (decI c)) a decBool dn m vis fe M eb r m' := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (byteOpGuard_specW p hp.lBOG (n + 1) _ vis c) h
  change byteOpGuardW p (n + 1) m vis c = some (r, s'.mem) at hW
  generalize s'.mem = m' at hW ⊢
  have hL := hp.toStrLitProg
  rw [byteOpGuardW.eq_2] at hW
  rcases h1 : callW p n "pin_at" [61] m with _ | ⟨r₁, m₁⟩
  · rw [h1] at hW; cases hW
  rw [h1, bW_some] at hW
  obtain ⟨s₁, rfl, hm1, -, hr1, hsz⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (pinAt_refines p hL.pinAt n _ a ⟨fun _ => hS.pins.toPinsFull⟩ 61) h1
  simp only at hm1; rw [hm1] at hW
  rcases h2 : callW p n "pin_at" [62] m with _ | ⟨r₂, m₂⟩
  · rw [h2] at hW; cases hW
  rw [h2, bW_some] at hW
  obtain ⟨s₂, rfl, hm2, -, hr2, hgt⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (pinAt_refines p hL.pinAt n _ a ⟨fun _ => hS.pins.toPinsFull⟩ 62) h2
  simp only at hm2; rw [hm2] at hW
  have hbv := pinAt_runLit hS.pins.toPinsFull 58 (by decide) (by decide)
  have hfi := pinAt_runLit hS.pins.toPinsFull 59 (by decide) (by decide)
  have hrun : (byteOpGuard fe (decI c)).run a =
      (if (decI c : NIdx) == decI (r₁.headD 0) then byteArraySupported fe
       else if (decI c : NIdx) == decI (r₂.headD 0) then
         (byteArraySupported fe >>= fun b => pure (b && (fe.find? (decI (pinW m (24 + 58)))).isSome &&
           (fe.find? (decI (pinW m (24 + 59)))).isSome))
       else byteOpGuardOfNatT fe (decI (pinW m (24 + 58))) (decI (pinW m (24 + 59)))).run a := by
    simp only [byteOpGuard, pinByteArraySize, pinByteArrayGetAsNat, pinBitVec, pinFin,
      PIN_BYTE_ARRAY_SIZE, PIN_BYTE_ARRAY_GET_AS_NAT, PIN_BIT_VEC, PIN_FIN, StateT.run_bind,
      show ((61 : Word).toNat) = 61 from rfl, show ((62 : Word).toNat) = 62 from rfl] at hsz hgt ⊢
    rw [hsz, except_ok_bind, hgt, except_ok_bind, hbv, except_ok_bind, hfi, except_ok_bind]
    rfl
  refine coreRef_congr hrun ?_
  rw [decI_beq _ _ hc hr1, decI_beq _ _ hc hr2]
  by_cases e1 : c = r₁.headD 0
  · rw [ite_eq_left e1] at hW
    simp only [e1, decide_true, ↓reduceIte]
    exact call_last hW fun _ _ h3 => byteArraySupported_call hp hS h3
  rw [ite_eq_right e1] at hW
  simp only [e1, decide_false, Bool.false_eq_true, ↓reduceIte]
  by_cases e2 : c = r₂.headD 0
  case neg =>
    rw [ite_eq_right e2] at hW
    simp only [e2, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact call_last hW fun _ _ h3 => byteOpGuardOfNat_call hp hS hbv hfi h3
  rw [ite_eq_left e2] at hW
  simp only [e2, decide_true, ↓reduceIte]
  rcases h3 : callW p n "byte_array_supported" [vis] m with _ | ⟨r₃, m₃⟩
  · rw [h3] at hW; cases hW
  rw [h3, bW_some] at hW
  have hP : m₃.arr64 PINS = m.arr64 PINS := (callW_byteFrame hp.cl (by decide) h3).byte_pins
  refine coreRef_bind (byteArraySupported_call hp hS h3) fun M₃ hS₃ => ?_
  have hbv3 := pinAt_same hS.pins.toPinsFull hS₃.pins.toPinsFull hP (by decide) hbv
  have hfi3 := pinAt_same hS.pins.toPinsFull hS₃.pins.toPinsFull hP (by decide) hfi
  by_cases h0 : r₃.headD 0 = 0
  · rw [ite_eq_left h0, Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    have hb : decBool r₃ = false := by unfold decBool; rw [h0]; rfl
    exact coreRef_ret hS₃ (by rw [hb]; rfl) (by unfold ResH HW; decide)
  rw [ite_eq_right h0] at hW
  have hb : decBool r₃ = true := by unfold decBool; simpa using h0
  rw [hb]
  -- `BitVec`
  rcases h5 : callW p n "pin_at" [58] m₃ with _ | ⟨r₅, m₅⟩
  · rw [h5] at hW; cases hW
  rw [h5, bW_some] at hW
  rcases h6 : callW p n "env_find" [r₅.headD 0, vis] m₅ with _ | ⟨r₆, m₆⟩
  · rw [h6] at hW; cases hW
  rw [h6, bW_some] at hW
  obtain ⟨e5, e6, hr5, hb6⟩ := pinFind hL hS₃ h5 h6
  subst m₅ m₆
  rw [show ((58 : Word).toNat) = 58 from rfl, hbv3, Except.ok.injEq, Prod.mk.injEq] at hr5
  rw [← hr5.1] at hb6
  by_cases h6' : r₆.headD 0 = 0
  · rw [ite_eq_left h6', Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    have : (fe.find? (decI (pinW m (24 + 58)))).isSome = false := by rw [← hb6, h6']; rfl
    exact coreRef_ret hS₃ (by rw [this]; rfl) (by unfold ResH HW; decide)
  rw [ite_eq_right h6'] at hW
  have hbv' : (fe.find? (decI (pinW m (24 + 58)))).isSome = true := by rw [← hb6]; simpa using h6'
  -- `Fin`
  rcases h7 : callW p n "pin_at" [59] m₃ with _ | ⟨r₇, m₇⟩
  · rw [h7] at hW; cases hW
  rw [h7, bW_some] at hW
  rcases h8 : callW p n "env_find" [r₇.headD 0, vis] m₇ with _ | ⟨r₈, m₈⟩
  · rw [h8] at hW; cases hW
  rw [h8, bW_some, Option.some.injEq, Prod.mk.injEq] at hW
  obtain ⟨rfl, rfl⟩ := hW
  obtain ⟨e7, e8, hr7, hb8⟩ := pinFind hL hS₃ h7 h8
  subst m₇ m₈
  rw [show ((59 : Word).toNat) = 59 from rfl, hfi3, Except.ok.injEq, Prod.mk.injEq] at hr7
  rw [← hr7.1] at hb8
  refine coreRef_ret hS₃ ?_ ?_
  · rw [hbv', ← hb8]
    unfold decBool
    simp only [List.headD_cons]
    generalize r₈.headD 0 = w
    by_cases hw : w = 0 <;> simp [hw]
  · unfold ResH HW; split <;> decide

end calls

end L.Arena
