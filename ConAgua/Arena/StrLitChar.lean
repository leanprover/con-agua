module

public import ConAgua.Arena.LdRd
public import ConAgua.Arena.StrLitTy
import ConAgua.Arena.GrindAttr
import ConAgua.L.ModelGen
import ConAgua.L.GrindAttr
import ConAgua.Arena.DefEqMid
import ConAgua.Arena.InferBodyLet
import ConAgua.Arena.StrLitCv
public import ConAgua.Arena.DeclNatBase
import ConAgua.Arena.StrLitCtor
import ConAgua.Arena.StrLitList
import ConAgua.Arena.ExprMk
import ConAgua.Arena.InferLeaves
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

open L.Ind (ntBW)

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

/-! ## The models -/

l_model sobTy_specW (p : Prog) (hp : p.lookup "string_of_byte_array_ty_ok" = some stringOfByteArrayTyOkL)
  fns [hp ↦ sobTyW list]
  specs [callW_spec p n "pin_at", callW_spec p n "const_e", callW_spec p n "intern_bvar",
    callW_spec p n "mk_app", callW_spec p n "mk_forall", callW_spec p n "str_cv"]
  grind [arena_grind] bind ntBW

l_model amkTy_specW (p : Prog) (hp : p.lookup "array_mk_ty_ok" = some arrayMkTyOkL)
  fns [hp ↦ amkTyW list]
  specs [callW_spec p n "pin_at", callW_spec p n "str_param_sort", callW_spec p n "str_ls1",
    callW_spec p n "intern_const", callW_spec p n "intern_bvar", callW_spec p n "mk_app",
    callW_spec p n "mk_forall", callW_spec p n "str_cv"]
  grind [arena_grind] bind ntBW

l_model bamkTy_specW (p : Prog) (hp : p.lookup "byte_array_mk_ty_ok" = some byteArrayMkTyOkL)
  fns [hp ↦ bamkTyW list]
  specs [callW_spec p n "pin_at", callW_spec p n "pin_word", callW_spec p n "str_ls1",
    callW_spec p n "intern_const", callW_spec p n "const_e", callW_spec p n "mk_app",
    callW_spec p n "mk_forall", callW_spec p n "str_cv"]
  grind [arena_grind] bind ntBW

l_model u8nTy_specW (p : Prog) (hp : p.lookup "uint8_of_nat_ty_ok" = some uint8OfNatTyOkL)
  fns [hp ↦ u8nTyW list]
  specs [callW_spec p n "pin_at", callW_spec p n "const_e", callW_spec p n "mk_forall",
    callW_spec p n "str_cv"]
  grind [arena_grind] bind ntBW

/-- The common tail of three of the models: the found record's level-parameter count and type
against the interned `t` (the twin's `lpFreeTyIs`). -/
def lpTailW (p : Prog) (n : Nat) (m : Mem) (found q t : Word) : Option (List Word × Mem) :=
  if found = 0 then some ([0], m)
  else ntBW (callW p n "str_cv" [q] m) fun c m₁ =>
    if c.tail.headD 0 = 0 ∧ c.tail.tail.headD 0 = t then some ([1], m₁) else some ([0], m₁)

/-- The leaves the type gates run before they read the found record. -/
def strTyLeafFns : List FnName :=
  ["pin_at", "pin_word", "const_e", "mk_forall", "mk_app", "str_ls1", "intern_const", "intern_bvar"]

section calls
variable (p : Prog) (hp : StrLitProg p) {n : Nat} {dn : NIdx → Option ConLeche.Name} {m m' : Mem}
  {a : AState} {vis : Word} {fe : IFEnv} {M : ModeMaps} {eb : Word} {r : List Word}
include hp

set_option maxRecDepth 8192 in
/-- **The type gates' leaves keep the record pool** (they are core functions). -/
theorem strTyLeaf_erec {f : FnName} (hf : f ∈ strTyLeafFns) {vs : List Word}
    (h : callW p n f vs m = some (r, m')) : erecP m' = erecP m :=
  (callW_erec_closedT hp.coreErec (by
    simp only [strTyLeafFns, List.mem_cons, List.mem_nil_iff, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) h).2.2.2

/-- **`mk_forall` refines `internE (.forallE …)` under `CoreS`.** -/
theorem mkForall_call (hS : CoreS dn m a vis fe M eb) {t b : Word}
    (h : callW p n "mk_forall" [t, b] m = some (r, m')) :
    CoreRef (internE (.forallE (decE t) (decE b))) a decH dn m vis fe M eb r m' := by
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (mkForall_spec p hp.spine.derb hp.forallFind hp.forallPush hp.internForall hp.mkForall n _ t b) h
  exact mkForall_core hS t b r hW

/-- A pin read keeps the twin's state. -/
theorem pinAt_st (hS : CoreS dn m a vis fe M eb) {w : Word} {k : Nat} (hw : w.toNat = k)
    (h : callW p n "pin_at" [w] m = some (r, m')) : AM.st (pinAt k) a = a := by
  obtain ⟨s', -, -, -, -, hrun⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (pinAt_refines p hp.pinAt n _ a ⟨fun _ => hS.pins⟩ w) h
  subst hw; unfold AM.st; rw [hrun]

/-- **The tail `lpFreeTyIs`** at a memory whose record pool is the one `found`, `q` were read at. -/
theorem lpTail_call {m₁ : Mem} (hS : CoreS dn m₁ a vis fe M eb) (he : erecP m₁ = erecP m)
    {found q t : Word} (hdec : found ≠ 0 → ∃ ci, decCI (erecP m) q.toNat = some ci) (ht : HW t)
    (hW : lpTailW p n m₁ found q t = some (r, m')) :
    CoreRef (pure (lpFreeTyIs (envFound m found q) (decE t)) : AM Bool) a decBool dn m₁ vis fe M eb
      r m' := by
  unfold lpTailW at hW
  by_cases hf0 : found = 0
  · rw [ite_eq_left hf0] at hW
    simp only [Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    simp only [envFound, hf0, ↓reduceIte, lpFreeTyIs]
    exact coreRef_ret hS rfl (by unfold ResH HW; decide)
  rw [ite_eq_right hf0] at hW
  obtain ⟨ci, hci⟩ := hdec hf0
  have hdf : envFound m found q = some ci := by simp only [envFound, hf0, ↓reduceIte, hci]
  rw [hdf]
  rw [← he] at hci
  bstep hW, h1 : callW p n "str_cv" [q] m₁ => c, m₂
  obtain ⟨rfl, -, hlen, hty, hhw⟩ := cv_call p hp hS hci h1
  have hle : ci.toConstantVal.levelParams.isEmpty = decide (c.tail.headD 0 = 0) := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_iff, ← List.length_eq_zero_iff, hlen]
    constructor
    · intro h; exact UInt64.toNat_inj.mp (by simpa using h)
    · intro h; rw [h]; rfl
  have hv : lpFreeTyIs (some ci) (decE t) =
      decide (c.tail.headD 0 = 0 ∧ c.tail.tail.headD 0 = t) := by
    simp only [lpFreeTyIs, hle, hty, decE_eq, decI_beq _ _ hhw ht, Bool.decide_and]
  rw [hv]
  by_cases hc : c.tail.headD 0 = 0 ∧ c.tail.tail.headD 0 = t
  · rw [ite_eq_left hc] at hW
    simp only [Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    exact coreRef_ret hS (by rw [decide_eq_true hc]; rfl) (by unfold ResH HW; decide)
  · rw [ite_eq_right hc] at hW
    simp only [Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    exact coreRef_ret hS (by rw [decide_eq_false hc]; rfl) (by unfold ResH HW; decide)

/-- **`string_of_byte_array_ty_ok` refines `stringOfByteArrayTyOk`.** -/
@[refines ConRon.Arena.stringOfByteArrayTyOk]
theorem stringOfByteArrayTyOk_call (hS : CoreS dn m a vis fe M eb) {found q : Word}
    (hdec : found ≠ 0 → ∃ ci, decCI (erecP m) q.toNat = some ci)
    (h : callW p n "string_of_byte_array_ty_ok" [found, q] m = some (r, m')) :
    CoreRef (stringOfByteArrayTyOk (envFound m found q)) a decBool dn m vis fe M eb r m' := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (sobTy_specW p hp.stringOfByteArrayTyOk (n + 1) _ found q) h
  change sobTyW p (n + 1) m found q = some (r, s'.mem) at hW
  generalize s'.mem = m' at hW ⊢
  simp only [sobTyW] at hW
  unfold stringOfByteArrayTyOk pinByteArray pinByteArrayIsValidUtf8 pinString
  bstep hW, h1 : callW p n "pin_at" [54] m => r₁, m₁
  have c1 := pinAt_call p hp hS rfl h1
  refine coreRef_bind c1 fun M₁ hS₁ => ?_
  bstep hW, h2 : callW p n "const_e" [r₁.headD 0] m₁ => r₂, m₂
  have c2 := constE_call p hp hS₁ c1.resOk h2
  refine coreRef_bind c2 fun M₂ hS₂ => ?_
  bstep hW, h3 : callW p n "pin_at" [55] m₂ => r₃, m₃
  have c3 := pinAt_call p hp hS₂ rfl h3
  refine coreRef_bind c3 fun M₃ hS₃ => ?_
  bstep hW, h4 : callW p n "const_e" [r₃.headD 0] m₃ => r₄, m₄
  have c4 := constE_call p hp hS₃ c3.resOk h4
  refine coreRef_bind c4 fun M₄ hS₄ => ?_
  bstep hW, h5 : callW p n "intern_bvar" [0] m₄ => r₅, m₅
  refine coreRef_bind (bvar_call p hp hS₄ h5) fun M₅ hS₅ => ?_
  bstep hW, h6 : callW p n "mk_app" [r₄.headD 0, r₅.headD 0] m₅ => r₆, m₆
  refine coreRef_bind (app_call p hp hS₅ h6) fun M₆ hS₆ => ?_
  bstep hW, h7 : callW p n "pin_at" [5] m₆ => r₇, m₇
  have c7 := pinAt_call p hp hS₆ rfl h7
  refine coreRef_bind c7 fun M₇ hS₇ => ?_
  bstep hW, h8 : callW p n "const_e" [r₇.headD 0] m₇ => r₈, m₈
  have c8 := constE_call p hp hS₇ c7.resOk h8
  refine coreRef_bind c8 fun M₈ hS₈ => ?_
  bstep hW, h9 : callW p n "mk_forall" [r₆.headD 0, r₈.headD 0] m₈ => r₉, m₉
  refine coreRef_bind (mkForall_call p hp hS₈ h9) fun M₉ hS₉ => ?_
  bstep hW, h10 : callW p n "mk_forall" [r₂.headD 0, r₉.headD 0] m₉ => r₁₀, m₁₀
  have c10 := mkForall_call p hp hS₉ h10
  refine coreRef_bind c10 fun M₁₀ hS₁₀ => ?_
  have e (f : FnName) (hf : f ∈ strTyLeafFns) {vs : List Word} {x y : Mem} {ρ : List Word}
      (hc : callW p n f vs x = some (ρ, y)) : erecP y = erecP x := strTyLeaf_erec p hp hf hc
  have he : erecP m₁₀ = erecP m := by
    rw [e _ (by decide) h10, e _ (by decide) h9, e _ (by decide) h8, e _ (by decide) h7,
      e _ (by decide) h6, e _ (by decide) h5, e _ (by decide) h4, e _ (by decide) h3,
      e _ (by decide) h2, e _ (by decide) h1]
  exact lpTail_call p hp hS₁₀ he hdec c10.resOk hW

/-- **`array_mk_ty_ok` refines `arrayMkTyOk`.** -/
@[refines ConRon.Arena.arrayMkTyOk]
theorem arrayMkTyOk_call (hS : CoreS dn m a vis fe M eb) {found q : Word}
    (hdec : found ≠ 0 → ∃ ci, decCI (erecP m) q.toNat = some ci)
    (hlps : ∀ ci, envFound m found q = some ci →
      ∃ ks, ci.toConstantVal.levelParams.mapM (denoteN a.store.ns) = some ks)
    (h : callW p n "array_mk_ty_ok" [found, q] m = some (r, m')) :
    CoreRef (arrayMkTyOk (envFound m found q)) a decBool dn m vis fe M eb r m' := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (amkTy_specW p hp.arrayMkTyOk (n + 1) _ found q) h
  change amkTyW p (n + 1) m found q = some (r, s'.mem) at hW
  generalize s'.mem = m' at hW ⊢
  simp only [amkTyW] at hW
  by_cases hf0 : found = 0
  · rw [ite_eq_left hf0] at hW
    simp only [Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    simp only [envFound, hf0, ↓reduceIte, arrayMkTyOk]
    exact coreRef_ret hS rfl (by unfold ResH HW; decide)
  rw [ite_eq_right hf0] at hW
  obtain ⟨ci, hci⟩ := hdec hf0
  have hfd : envFound m found q = some ci := by simp only [envFound, hf0, ↓reduceIte, hci]
  rw [hfd]
  bstep hW, h1 : callW p n "str_cv" [q] m => c, m₁
  obtain ⟨hm₁, hsl, hlen, hty, hhw⟩ := cv_call p hp hS hci h1
  subst m₁
  obtain ⟨ks, hks⟩ := hlps ci hfd
  dsimp only [arrayMkTyOk]
  generalize ci.toConstantVal = cv at hsl hlen hty hks
  by_cases hl : c.tail.headD 0 ≠ 1
  · rw [ite_eq_left hl] at hW
    simp only [Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    split
    · rename_i x hx; exact absurd hx (lp_ne hlen hl x)
    · exact coreRef_ret hS rfl (by unfold ResH HW; decide)
  rw [ite_eq_right hl] at hW
  have hl' : c.tail.headD 0 = 1 := by simpa using hl
  obtain ⟨hlp, hw⟩ := lp_one hsl hl'
  rw [hlp]
  dsimp only
  rw [hlp] at hks
  have hden : ∃ x, denoteN a.store.ls.ns (decI (erRd m (c.headD 0))) = some x := by
    cases hx : denoteN a.store.ns (decI (erRd m (c.headD 0))) with
    | none => rw [List.mapM_cons, hx] at hks; simp at hks
    | some x => exact ⟨x, hx⟩
  rw [L.Ind.erRd_foldN] at hW
  unfold pinList pinArray
  bstep hW, h2 : callW p n "str_param_sort" [erRd m (c.headD 0)] m => s, m₂
  refine paramSort_run p hp hS hw hden h2 fun M₂ a₂ hpl hso hpd₂ hS₂ => ?_
  bstep hW, h3 : callW p n "str_ls1" [s.headD 0] m₂ => l, m₃
  have R3 := ls1_call p hp hS₂ hpl hpd₂ h3
  have hl3 := ls1_den p hp hS₂ hpl h3 hpd₂
  refine coreRef_bind R3 fun M₃ hS₃ => ?_
  bstep hW, h4 : callW p n "pin_at" [7] m₃ => i, m₄
  have c4 := pinAt_call p hp hS₃ rfl h4
  refine coreRef_bind c4 fun M₄ hS₄ => ?_
  bstep hW, h5 : callW p n "intern_const" [i.headD 0, l.headD 0] m₄ => y₁, m₅
  have c5 := const_call p hp hS₄ c4.resOk R3.resOk h5 (by rw [pinAt_st p hp hS₃ (k := PIN_LIST) rfl h4]; exact hl3)
  refine coreRef_bind c5 fun M₅ hS₅ => ?_
  bstep hW, h6 : callW p n "pin_at" [57] m₅ => j, m₆
  have c6 := pinAt_call p hp hS₅ rfl h6
  refine coreRef_bind c6 fun M₆ hS₆ => ?_
  bstep hW, h7 : callW p n "intern_const" [j.headD 0, l.headD 0] m₆ => y₂, m₇
  refine coreRef_bind (const_call p hp hS₆ c6.resOk R3.resOk h7 (by
    rw [pinAt_st p hp hS₅ (k := PIN_ARRAY) rfl h6]
    exact lss_den (by rw [pinAt_st p hp hS₃ (k := PIN_LIST) rfl h4]; exact hl3) (keeps_cpl_internConst _ _) c5 rfl))
    fun M₇ hS₇ => ?_
  bstep hW, h8 : callW p n "intern_bvar" [0] m₇ => x₀, m₈
  refine coreRef_bind (bvar_call p hp hS₇ h8) fun M₈ hS₈ => ?_
  bstep hW, h9 : callW p n "intern_bvar" [1] m₈ => x₁, m₉
  refine coreRef_bind (bvar_call p hp hS₈ h9) fun M₉ hS₉ => ?_
  bstep hW, h10 : callW p n "mk_app" [y₁.headD 0, x₀.headD 0] m₉ => d, m₁₀
  refine coreRef_bind (app_call p hp hS₉ h10) fun M₁₀ hS₁₀ => ?_
  bstep hW, h11 : callW p n "mk_app" [y₂.headD 0, x₁.headD 0] m₁₀ => e, m₁₁
  refine coreRef_bind (app_call p hp hS₁₀ h11) fun M₁₁ hS₁₁ => ?_
  bstep hW, h12 : callW p n "mk_forall" [d.headD 0, e.headD 0] m₁₁ => g, m₁₂
  refine coreRef_bind (mkForall_call p hp hS₁₁ h12) fun M₁₂ hS₁₂ => ?_
  bstep hW, h13 : callW p n "mk_forall" [s.tail.headD 0, g.headD 0] m₁₂ => t, m₁₃
  have c13 := mkForall_call p hp hS₁₂ h13
  refine coreRef_bind c13 fun M₁₃ hS₁₃ => ?_
  rw [hty]
  show CoreRef (pure ((decI (c.tail.tail.headD 0) : EIdx) == decI (t.headD 0))) _ _ _ _ _ _ _ _ _ _ _
  rw [decI_beq _ _ hhw c13.resOk]
  by_cases hc : c.tail.tail.headD 0 = t.headD 0
  · rw [ite_eq_left hc] at hW
    simp only [Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    exact coreRef_ret hS₁₃ (by rw [decide_eq_true hc]; rfl) (by unfold ResH HW; decide)
  · rw [ite_eq_right hc] at hW
    simp only [Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    exact coreRef_ret hS₁₃ (by rw [decide_eq_false hc]; rfl) (by unfold ResH HW; decide)

/-- **`byte_array_mk_ty_ok` refines `byteArrayMkTyOk`.** -/
@[refines ConRon.Arena.byteArrayMkTyOk]
theorem byteArrayMkTyOk_call (hS : CoreS dn m a vis fe M eb) {found q : Word}
    (hdec : found ≠ 0 → ∃ ci, decCI (erecP m) q.toNat = some ci)
    (h : callW p n "byte_array_mk_ty_ok" [found, q] m = some (r, m')) :
    CoreRef (byteArrayMkTyOk (envFound m found q)) a decBool dn m vis fe M eb r m' := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (bamkTy_specW p hp.byteArrayMkTyOk (n + 1) _ found q) h
  change bamkTyW p (n + 1) m found q = some (r, s'.mem) at hW
  generalize s'.mem = m' at hW ⊢
  simp only [bamkTyW] at hW
  unfold byteArrayMkTyOk pinArray pinUInt8 pinByteArray
  bstep hW, h1 : callW p n "pin_at" [57] m => r₁, m₁
  have c1 := pinAt_call p hp hS rfl h1
  refine coreRef_bind c1 fun M₁ hS₁ => ?_
  bstep hW, h2 : callW p n "pin_word" [53] m₁ => r₂, m₂
  bstep hW, h3 : callW p n "str_ls1" [r₂.headD 0] m₂ => r₃, m₃
  bstep hW, h4 : callW p n "intern_const" [r₁.headD 0, r₃.headD 0] m₃ => r₄, m₄
  refine coreRef_bind (dec₁ := decH) (ok₁ := ResH) (r₁ := r₄) (m₁ := m₄) (T₁ := constEZero (decI (r₁.headD 0)))
    ?_ fun M₄ hS₄ => ?_
  · unfold constEZero
    have c2 := pinZero_call p hp hS₁ h2
    refine coreRef_bind c2 fun M₂ hS₂ => ?_
    obtain ⟨hm2, -, hr2⟩ := callW_pinWord p hp.pinWord n m₁ 53 r₂ m₂ h2
    have c3 := ls1_call p hp hS₂ c2.resOk (zero_den hS₂ (by rw [hr2, hm2])) h3
    refine coreRef_bind c3 fun M₃ hS₃ => ?_
    have hd3 := ls1_den p hp hS₂ c2.resOk h3 (zero_den hS₂ (by rw [hr2, hm2]))
    exact const_call p hp hS₃ c1.resOk c3.resOk h4 hd3
  bstep hW, h5 : callW p n "pin_at" [59] m₄ => r₅, m₅
  have c5 := pinAt_call p hp hS₄ rfl h5
  refine coreRef_bind c5 fun M₅ hS₅ => ?_
  bstep hW, h6 : callW p n "const_e" [r₅.headD 0] m₅ => r₆, m₆
  have c6 := constE_call p hp hS₅ c5.resOk h6
  refine coreRef_bind c6 fun M₆ hS₆ => ?_
  bstep hW, h7 : callW p n "mk_app" [r₄.headD 0, r₆.headD 0] m₆ => r₇, m₇
  refine coreRef_bind (app_call p hp hS₆ h7) fun M₇ hS₇ => ?_
  bstep hW, h8 : callW p n "pin_at" [54] m₇ => r₈, m₈
  have c8 := pinAt_call p hp hS₇ rfl h8
  refine coreRef_bind c8 fun M₈ hS₈ => ?_
  bstep hW, h9 : callW p n "const_e" [r₈.headD 0] m₈ => r₉, m₉
  have c9 := constE_call p hp hS₈ c8.resOk h9
  refine coreRef_bind c9 fun M₉ hS₉ => ?_
  bstep hW, h10 : callW p n "mk_forall" [r₇.headD 0, r₉.headD 0] m₉ => r₁₀, m₁₀
  have c10 := mkForall_call p hp hS₉ h10
  refine coreRef_bind c10 fun M₁₀ hS₁₀ => ?_
  have e (f : FnName) (hf : f ∈ strTyLeafFns) {vs : List Word} {x y : Mem} {ρ : List Word}
      (hc : callW p n f vs x = some (ρ, y)) : erecP y = erecP x := strTyLeaf_erec p hp hf hc
  have he : erecP m₁₀ = erecP m := by
    rw [e _ (by decide) h10, e _ (by decide) h9, e _ (by decide) h8, e _ (by decide) h7,
      e _ (by decide) h6, e _ (by decide) h5, e _ (by decide) h4, e _ (by decide) h3,
      e _ (by decide) h2, e _ (by decide) h1]
  exact lpTail_call p hp hS₁₀ he hdec c10.resOk hW

/-- **`uint8_of_nat_ty_ok` refines `uint8OfNatTyOk`.** -/
@[refines ConRon.Arena.uint8OfNatTyOk]
theorem uint8OfNatTyOk_call (hS : CoreS dn m a vis fe M eb) {found q : Word}
    (hdec : found ≠ 0 → ∃ ci, decCI (erecP m) q.toNat = some ci)
    (h : callW p n "uint8_of_nat_ty_ok" [found, q] m = some (r, m')) :
    CoreRef (uint8OfNatTyOk (envFound m found q)) a decBool dn m vis fe M eb r m' := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (u8nTy_specW p hp.uint8OfNatTyOk (n + 1) _ found q) h
  change u8nTyW p (n + 1) m found q = some (r, s'.mem) at hW
  generalize s'.mem = m' at hW ⊢
  simp only [u8nTyW] at hW
  unfold uint8OfNatTyOk pinNat pinUInt8
  bstep hW, h1 : callW p n "pin_at" [1] m => r₁, m₁
  have c1 := pinAt_call p hp hS rfl h1
  refine coreRef_bind c1 fun M₁ hS₁ => ?_
  bstep hW, h2 : callW p n "pin_at" [59] m₁ => r₂, m₂
  have c2 := pinAt_call p hp hS₁ rfl h2
  refine coreRef_bind c2 fun M₂ hS₂ => ?_
  simp only [arrowConsts, bind_assoc]
  bstep hW, h3 : callW p n "const_e" [r₁.headD 0] m₂ => r₃, m₃
  refine coreRef_bind (constE_call p hp hS₂ c1.resOk h3) fun M₃ hS₃ => ?_
  bstep hW, h4 : callW p n "const_e" [r₂.headD 0] m₃ => r₄, m₄
  refine coreRef_bind (constE_call p hp hS₃ c2.resOk h4) fun M₄ hS₄ => ?_
  bstep hW, h5 : callW p n "mk_forall" [r₃.headD 0, r₄.headD 0] m₄ => r₅, m₅
  have c5 := mkForall_call p hp hS₄ h5
  refine coreRef_bind c5 fun M₅ hS₅ => ?_
  have e (f : FnName) (hf : f ∈ strTyLeafFns) {vs : List Word} {x y : Mem} {ρ : List Word}
      (hc : callW p n f vs x = some (ρ, y)) : erecP y = erecP x := strTyLeaf_erec p hp hf hc
  have he : erecP m₅ = erecP m := by
    rw [e _ (by decide) h5, e _ (by decide) h4, e _ (by decide) h3, e _ (by decide) h2,
      e _ (by decide) h1]
  exact lpTail_call p hp hS₅ he hdec c5.resOk hW

end calls

end L.Arena
