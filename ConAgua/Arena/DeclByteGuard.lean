module

public import ConAgua.Arena.DeclByteSpec
public import ConAgua.Arena.StrLitChar
public import ConAgua.Arena.StrLitList
import ConAgua.Arena.WhnfDeltaRefine
import ConAgua.Arena.DefEqMid
import ConAgua.Arena.InferLeaves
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

/-- The lookups of the guards' proofs: `byte_op_stored_ok`'s, the literal gates' (`StrLitProg`),
the guards. -/
structure ByteGuardProg (p : Prog) : Prop extends ByteStoredProg p, StrLitProg p where
  lBASRest : p.lookup "byte_array_supported_rest" = some byteArraySupportedRest
  lBAS : p.lookup "byte_array_supported" = some byteArraySupportedL
  lBLS : p.lookup "byte_lit_supported" = some byteLitSupportedL
  lBOGNat : p.lookup "byte_op_guard_of_nat" = some byteOpGuardOfNat
  lBOG : p.lookup "byte_op_guard" = some byteOpGuardL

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
    (hR : ∀ r₃ m₃ a₃ M', CoreS dn m₃ a₃ vis fe M' eb → ResH r₃ → body r₃ m₃ = some (r, m') →
      CoreRef (g (decBool r₃)) a₃ dec dn m₃ vis fe M' eb r m' ok) :
    CoreRef (pinAt i.toNat >>= fun x => T (fe.find? x) >>= g) a dec dn m vis fe M eb r m' ok := by
  rcases h1 : callW p n "pin_at" [i] m with _ | ⟨r₁, m₁⟩
  · rw [h1] at hW; cases hW
  rw [h1, bW_some] at hW
  obtain ⟨s', rfl, hm, -, hpw, -⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (pinAt_refines p hp.pinAt n _ a ⟨fun _ => hS.pins⟩ i) h1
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
  exact coreRef_bind hG3 fun M' hS3 => hR r₃ m₃ _ M' hS3 hG3.resOk hW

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
theorem ret_step {r₃ : List Word} (hS : CoreS dn m a vis fe M eb) (hr : ResH r₃)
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
  have h := gate_find hp (g := pure) hS i hW hG fun _ _ _ _ hS₃ hr hW₃ => ret_step hS₃ hr hW₃
  simpa only [bind_pure] using h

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
  refine gate_find hL hS 59 hW (fun _ _ _ _ hd _ h3 => uint8TyOk_call p hL hS hd h3)
    fun r₃ m₃ a₃ M₃ hS₃ _ hW₃ => and_step hS₃ hW₃ fun hW₄ => ?_
  refine gate_find hL hS₃ 7 hW₄ (fun _ _ _ _ hd hl h3 => listTyOk_call p hL hS₃ hd hl h3)
    fun r₆ m₆ a₆ M₆ hS₆ _ hW₆ => and_step hS₆ hW₆ fun hW₇ => ?_
  refine gate_find hL hS₆ 8 hW₇ (fun _ _ _ _ hd hl h3 => listNilTyOk_call p hL hS₆ hd hl h3)
    fun r₉ m₉ a₉ M₉ hS₉ _ hW₉ => and_step hS₉ hW₉ fun hW₁₀ => ?_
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
  refine gate_find hL hS₁ 54 hW₂ (fun _ _ _ _ hd _ h3 => byteArrayTyOk_call p hL hS₁ hd h3)
    fun _ _ _ _ hS₄ _ hW₄ => and_step hS₄ hW₄ fun hW₅ => ?_
  refine gate_find hL hS₄ 56 hW₅ (fun _ _ _ _ hd _ h3 => byteArrayMkTyOk_call p hL hS₄ hd h3)
    fun _ _ _ _ hS₇ _ hW₇ => and_step hS₇ hW₇ fun hW₈ => ?_
  refine gate_find hL hS₇ 57 hW₈ (fun _ _ _ _ hd hl h3 => arrayTyOk_call p hL hS₇ hd hl h3)
    fun _ _ _ _ hS₁₀ _ hW₁₀ => and_step hS₁₀ hW₁₀ fun hW₁₁ => ?_
  refine gate_find hL hS₁₀ 58 hW₁₁ (fun _ _ _ _ hd hl h3 => arrayMkTyOk_call p hL hS₁₀ hd hl h3)
    fun _ _ _ _ hS₁₃ _ hW₁₃ => and_step hS₁₃ hW₁₃ fun hW₁₄ => ?_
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
  exact gate_last hL hS₁ 60 hW₂ fun _ _ _ _ hd _ h3 => uint8OfNatTyOk_call p hL hS₁ hd h3

end calls

end L.Arena
