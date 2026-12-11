module

public import ConAgua.Arena.LdRd
public import ConAgua.Arena.StrLitTy
import ConAgua.Arena.GrindAttr
import ConAgua.L.ModelGen
import ConAgua.L.GrindAttr
import ConAgua.Arena.DefEqMid
import ConAgua.Arena.InferBodyLet
import ConAgua.Arena.StrLitCv
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.WP.Triple.SpecLemmas
import all ConAgua.Arena.StrLit

@[expose] public section

/-!
# The byte array literal's type gates under `CoreS`

`string_of_byte_array_ty_ok`, `array_mk_ty_ok`, `byte_array_mk_ty_ok`, `uint8_of_nat_ty_ok`: a run of
pin reads and interning that builds the expected type, then (at a found record) `str_cv`, the
level-parameter count and the type compared as handles, as the twin's `lpFreeTyIs`. The steps
chain the leaves with `coreRef_bind`; a pin read is a pure step (`pin_step`, `pin_stepAny` for the
literal slots `52‥65`, `pinWord_step`).
-/

open ConRon.Arena
open Std.WP
open scoped Lean.Order

set_option experimental.vcgen true

namespace L.Arena

/-! ## Steps -/

/-- Only the result's head word counts for a `Bool` result. -/
theorem strHead_ref {T : AM Bool} {a : AState} {dn : NIdx → Option ConLeche.Name} {m m' : Mem}
    {vis : Word} {fe : IFEnv} {M : ModeMaps} {eb : Word} {r r' : List Word}
    (he : r.headD 0 = r'.headD 0) (h : CoreRef T a decBool dn m vis fe M eb r' m') :
    CoreRef T a decBool dn m vis fe M eb r m' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2, by rw [h3]; unfold decBool; rw [he], by unfold ResH; rw [he]; exact h4⟩

section steps
variable (p : Prog) (hp : StrLitProg p) {n : Nat} {dn : NIdx → Option ConLeche.Name} {m m' : Mem}
  {a : AState} {vis : Word} {fe : IFEnv} {M : ModeMaps} {eb : Word} {r : List Word}
include hp

/-- **A `pin_at` read, then the rest**: the twin's `pinAt` reads the same name. -/
theorem pin_step {β : Type} [Inhabited β] {f : NIdx → AM β} {dec : List Word → β}
    {ok : List Word → Prop} (hS : CoreS dn m a vis fe M eb) {i : Word} {rp : List Word} {mp : Mem}
    (hc : callW p n "pin_at" [i] m = some (rp, mp))
    (h : CoreRef (f (decI (rp.headD 0))) a dec dn m vis fe M eb r m' ok) (hi51 : i.toNat < 51 := by decide) :
    CoreRef (pinAt i.toNat >>= f) a dec dn m vis fe M eb r m' ok := by
  obtain ⟨-, -, hi, hr⟩ := callW_pinAt p hp.pinAt n m i rp mp hc hi51
  refine coreRef_congr ?_ h
  rw [StateT.run_bind, pinAt_run hS.pins _ hi, except_ok_bind, hr]

/-- **A `pin_word(53)` read, then the rest**: the twin's `pinZeroLevel`. -/
theorem pinWord_step {β : Type} [Inhabited β] {f : LIdx → AM β} {dec : List Word → β}
    {ok : List Word → Prop} (hS : CoreS dn m a vis fe M eb) {rp : List Word} {mp : Mem}
    (hc : callW p n "pin_word" [53] m = some (rp, mp))
    (h : CoreRef (f (decI (rp.headD 0))) a dec dn m vis fe M eb r m' ok) :
    CoreRef (pinZeroLevel >>= f) a dec dn m vis fe M eb r m' ok := by
  obtain ⟨-, -, hr⟩ := callW_pinWord p hp.pinWord n m 53 rp mp hc
  refine coreRef_congr ?_ h
  rw [StateT.run_bind, pinZeroLevel_run hS.pins, except_ok_bind, hr]; rfl

/-- **The `∀` tail as the last step.** -/
theorem faEq_step (hS : CoreS dn m a vis fe M eb) {ty X Y w : Word} (hty : HW ty) (hX : HW X)
    (hY : HW Y) (h : faEqW p n m ty X Y = some (w, m')) (hr : r.headD 0 = w) :
    CoreRef (faEqT (decI ty) (decE X) (decE Y)) a decBool dn m vis fe M eb r m' := by
  obtain ⟨hrun, rfl, hw⟩ := faEqW_ok hp.eView hS.arena.base hty hX hY h
  exact cref_run hrun (coreAfter_refl hS) (by unfold decBool; rw [hr])
    (by unfold ResH; rw [hr]; exact hw)

/-- **A `pin_at` read of any slot, then the rest** (`pinAt_refines`: the literal slots too). -/
theorem pin_stepAny {β : Type} [Inhabited β] {f : NIdx → AM β} {dec : List Word → β}
    {ok : List Word → Prop} (hS : CoreS dn m a vis fe M eb) {i : Word} {rp : List Word} {mp : Mem}
    (hc : callW p n "pin_at" [i] m = some (rp, mp))
    (h : CoreRef (f (decI (rp.headD 0))) a dec dn m vis fe M eb r m' ok) :
    CoreRef (pinAt i.toNat >>= f) a dec dn m vis fe M eb r m' ok := by
  obtain ⟨s', -, -, -, -, hrun⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (pinAt_refines p hp.pinAt n _ a ⟨fun _ => hS.pins⟩ i) hc
  refine coreRef_congr ?_ h
  rw [StateT.run_bind, hrun, except_ok_bind]

end steps

section calls
variable (p : Prog) (hp : StrLitProg p) {n : Nat} {dn : NIdx → Option ConLeche.Name} {m m' : Mem}
  {a : AState} {vis : Word} {fe : IFEnv} {M : ModeMaps} {eb : Word} {r : List Word}
include hp

/-- **`string_of_byte_array_ty_ok` refines `stringOfByteArrayTyOk`.** -/
@[refines ConRon.Arena.stringOfByteArrayTyOk]
theorem stringOfByteArrayTyOk_call (hS : CoreS dn m a vis fe M eb) {found q : Word}
    (hdec : found ≠ 0 → ∃ ci, decCI (erecP m) q.toNat = some ci)
    (h : callW p n "string_of_byte_array_ty_ok" [found, q] m = some (r, m')) :
    CoreRef (stringOfByteArrayTyOk (envFound m found q)) a decBool dn m vis fe M eb r m' := by
  sorry

/-- **`array_mk_ty_ok` refines `arrayMkTyOk`.** -/
@[refines ConRon.Arena.arrayMkTyOk]
theorem arrayMkTyOk_call (hS : CoreS dn m a vis fe M eb) {found q : Word}
    (hdec : found ≠ 0 → ∃ ci, decCI (erecP m) q.toNat = some ci)
    (hlps : ∀ ci, envFound m found q = some ci →
      ∃ ks, ci.toConstantVal.levelParams.mapM (denoteN a.store.ns) = some ks)
    (h : callW p n "array_mk_ty_ok" [found, q] m = some (r, m')) :
    CoreRef (arrayMkTyOk (envFound m found q)) a decBool dn m vis fe M eb r m' := by
  sorry

/-- **`byte_array_mk_ty_ok` refines `byteArrayMkTyOk`.** -/
@[refines ConRon.Arena.byteArrayMkTyOk]
theorem byteArrayMkTyOk_call (hS : CoreS dn m a vis fe M eb) {found q : Word}
    (hdec : found ≠ 0 → ∃ ci, decCI (erecP m) q.toNat = some ci)
    (h : callW p n "byte_array_mk_ty_ok" [found, q] m = some (r, m')) :
    CoreRef (byteArrayMkTyOk (envFound m found q)) a decBool dn m vis fe M eb r m' := by
  sorry

/-- **`uint8_of_nat_ty_ok` refines `uint8OfNatTyOk`.** -/
@[refines ConRon.Arena.uint8OfNatTyOk]
theorem uint8OfNatTyOk_call (hS : CoreS dn m a vis fe M eb) {found q : Word}
    (hdec : found ≠ 0 → ∃ ci, decCI (erecP m) q.toNat = some ci)
    (h : callW p n "uint8_of_nat_ty_ok" [found, q] m = some (r, m')) :
    CoreRef (uint8OfNatTyOk (envFound m found q)) a decBool dn m vis fe M eb r m' := by
  sorry

end calls

end L.Arena
