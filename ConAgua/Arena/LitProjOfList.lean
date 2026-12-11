module

public import ConAgua.Arena.LitProjRefine
import ConAgua.Arena.InferLeaves
import ConAgua.Arena.ErecVocab
import ConAgua.Arena.RecLayout.CIDec
import ConAgua.L.ModelGen
import all ConAgua.Arena.LitProj

@[expose] public section

/-!
# `str_of_list_expand` refines `strOfListExpand` (lane `ronsync17`, helper `ronsync17-core`)

The old string-literal rule's expansion (con-leche task 662): its guard `of_list_on` (`String`'s
table, `String.ofList : List.{0} Char → String` and `Char.ofNat : Nat → Char` definitions, `Char :
Type`) over `defn_lp_free_ty_is`, `arrow_consts`, `list_char_ty`; the expansion itself is
`str_lit_ctor` (`strLitCtor_core`).
-/

open ConRon.Arena
open Std.WP
open scoped Lean.Order

set_option experimental.vcgen true

namespace L.Arena

l_model defnLpFreeTyIs_spec (p : Prog) (hp : p.lookup "defn_lp_free_ty_is" = some defnLpFreeTyIsL)
  fns [hp ↦ dlftW]
  grind [arena_grind] extra [ld64_rdT_spec, evalE_tld, tld]

l_model arrowConsts_spec (p : Prog) (hp : p.lookup "arrow_consts" = some arrowConstsL)
  fns [hp ↦ arrowW]
  specs [callW_spec p n "const_e", callW_spec p n "mk_forall"]
  grind [arena_grind] finish [L.Ind.ntBW] gen 30 bind L.Ind.ntBW pfuel

l_model listCharTy_spec (p : Prog) (hp : p.lookup "list_char_ty" = some listCharTyL)
  fns [hp ↦ lctW]
  specs [callW_spec p n "pin_at", callW_spec p n "const_e_zero", callW_spec p n "const_e",
    callW_spec p n "mk_app"]
  grind [arena_grind] finish [L.Ind.ntBW] gen 30 bind L.Ind.ntBW pfuel

l_model charOfNatOk_spec (p : Prog) (hp : p.lookup "char_of_nat_ok" = some charOfNatOkL)
  fns [hp ↦ conW]
  specs [callW_spec p n "pin_at", callW_spec p n "arrow_consts", callW_spec p n "defn_lp_free_ty_is"]
  grind [arena_grind] finish [L.Ind.ntBW] gen 30 bind L.Ind.ntBW pfuel

l_model stringOfListOk_spec (p : Prog) (hp : p.lookup "string_of_list_ok" = some stringOfListOkL)
  fns [hp ↦ solW]
  specs [callW_spec p n "list_char_ty", callW_spec p n "pin_at", callW_spec p n "const_e",
    callW_spec p n "mk_forall", callW_spec p n "defn_lp_free_ty_is"]
  grind [arena_grind] finish [L.Ind.ntBW] gen 30 bind L.Ind.ntBW pfuel

l_model ofListOn_spec (p : Prog) (hp : p.lookup "of_list_on" = some ofListOnL)
  fns [hp ↦ olW]
  specs [callW_spec p n "str_table_ok", callW_spec p n "pin_at", callW_spec p n "env_find",
    callW_spec p n "string_of_list_ok", callW_spec p n "char_of_nat_ok", callW_spec p n "char_ty_ok"]
  grind [arena_grind]

l_model strOfListExpand_spec (p : Prog) (hp : p.lookup "str_of_list_expand" = some strOfListExpandL)
  fns [hp ↦ soleW tuple]
  specs [callW_spec p n "pin_word", callW_spec p n "pin_at", callW_spec p n "of_list_on",
    callW_spec p n "str_lit_ctor"]
  grind [arena_grind] fold [tierW, idxW]
  extra [evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]

/-- What `str_of_list_expand`'s refinement needs of a program. -/
structure OfListProg (p : Prog) : Prop where
  lp : LitProjProg p
  derb : p.lookup "der_b" = some derB
  faf : p.lookup "forall_find" = some forallFind
  fap : p.lookup "forall_push" = some forallPush
  fai : p.lookup "intern_forall" = some internForallL
  mkfa : p.lookup "mk_forall" = some mkForall
  envrow : p.lookup "env_row_get" = some envRowGetL
  baserow : p.lookup "base_row_get" = some baseRowGetL
  envfind : p.lookup "env_find" = some envFindL
  dlft : p.lookup "defn_lp_free_ty_is" = some defnLpFreeTyIsL
  arrow : p.lookup "arrow_consts" = some arrowConstsL
  lct : p.lookup "list_char_ty" = some listCharTyL
  con : p.lookup "char_of_nat_ok" = some charOfNatOkL
  sol : p.lookup "string_of_list_ok" = some stringOfListOkL
  ol : p.lookup "of_list_on" = some ofListOnL
  sole : p.lookup "str_of_list_expand" = some strOfListExpandL

/-- The leaves of `of_list_on`'s type constructions; each keeps the record pool (they are core
functions: `callW_erec_closedT`). -/
def olLeafFns : List FnName :=
  ["pin_at", "pin_word", "const_e", "mk_forall", "mk_app", "str_ls1", "intern_const"]

/-- **The leaves keep the record pool**: `of_list_on` reads `String.ofList`'s record before it
builds the expected type, and the twin reads it at once. -/
def ErecKeptOL (p : Prog) : Prop :=
  ∀ (n : Nat) (f : FnName) (vs : List Word) (m : Mem) (r : List Word) (m' : Mem),
    f ∈ olLeafFns → callW p n f vs m = some (r, m') → erecP m' = erecP m

/-- A result read at its first word only. -/
theorem cref_head {α : Type} [Inhabited α] {T : AM α} {a : AState} {dec : List Word → α}
    {dn : NIdx → Option ConLeche.Name} {m m' : Mem} {vis : Word} {fe : IFEnv} {M : ModeMaps}
    {eb : Word} {r₁ r : List Word} (hd : ∀ x y : List Word, x.headD 0 = y.headD 0 → dec x = dec y)
    (h : CoreRef T a dec dn m vis fe M eb r₁ m') (he : r₁.headD 0 = r.headD 0) :
    CoreRef T a dec dn m vis fe M eb r m' :=
  ⟨h.run, h.after, by rw [h.res]; exact hd _ _ he, by unfold ResH; rw [← he]; exact h.resOk⟩

theorem decH_head : ∀ x y : List Word, x.headD 0 = y.headD 0 → decH x = decH y :=
  fun _ _ h => by simp only [decH, h]

theorem decBool_head : ∀ x y : List Word, x.headD 0 = y.headD 0 → decBool x = decBool y :=
  fun _ _ h => by simp only [decBool, h]

theorem envFound_erec {m m' : Mem} (h : erecP m' = erecP m) (f q : Word) :
    envFound m' f q = envFound m f q := by
  simp only [envFound, h]

section calls
variable (p : Prog) (hp : OfListProg p) {n : Nat} {dn : NIdx → Option ConLeche.Name} {m m' : Mem}
  {a : AState} {vis : Word} {fe : IFEnv} {M : ModeMaps} {eb : Word} {r : List Word}
include hp

/-- **`defn_lp_free_ty_is(found, q, t)` is `defnLpFreeTyIs`**, a read of the record. -/
@[refines ConRon.Arena.defnLpFreeTyIs]
theorem dlft_call (hS : CoreS dn m a vis fe M eb) {found q t : Word}
    (hdec : found ≠ 0 → ∃ ci, decCI (erecP m) q.toNat = some ci) (ht : HW t)
    (h : callW p n "defn_lp_free_ty_is" [found, q, t] m = some (r, m')) :
    CoreRef (pure (defnLpFreeTyIs (envFound m found q) (decE t)) : AM Bool) a decBool dn m vis fe M eb
      r m' := by
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (defnLpFreeTyIs_spec p hp.dlft n _ found q t) h
  simp only [dlftW, L.Ind.erRd_foldN] at hW
  have hres : ∀ (v : Bool), decBool r = v → (r.headD 0 = 0 ∨ r.headD 0 = 1) → s'.mem = m →
      CoreRef (pure v : AM Bool) a decBool dn m vis fe M eb r s'.mem := by
    intro v hv hr hm
    rw [hm]
    exact cref_run (v := v) rfl (coreAfter_refl hS) hv.symm
      (by unfold ResH HW; rcases hr with h | h <;> rw [h] <;> decide)
  by_cases f0 : found = 0
  · simp only [f0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨hr, hm⟩ := hW
    simp only [envFound, f0, ↓reduceIte]
    exact hres false (by unfold decBool; rw [← hr]; rfl) (.inl hr.symm) hm.symm
  simp only [f0, ↓reduceIte] at hW
  obtain ⟨ci, hci⟩ := hdec f0
  have hdf : envFound m found q = some ci := by simp only [envFound, f0, ↓reduceIte, hci]
  rw [hdf]
  obtain ⟨wk, e, hx⟩ := decCI_cases hci
  have hk : erRd m q = wk := (erRdOK m).rd _ _ e
  simp only [hk] at hW
  by_cases k1 : wk = 1
  · have hk1 : wk.toNat = 1 := by rw [k1]; rfl
    obtain ⟨cv, v, hi, hcv, -, -, rfl⟩ : ∃ cv v hi, decCV (erecP m) (q.toNat + CI.cv.toNat) = some cv ∧
        hd? (erecP m) (q.toNat + CI.defnValue.toNat) = some v ∧
        decHint (erecP m) (q.toNat + CI.defnHint.toNat) = some hi ∧ ci = .defnInfo cv v hi := by
      rcases hx with ⟨h0, -⟩ | ⟨-, h⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
      all_goals first | exact h | omega
    obtain ⟨-, -, -, hlen, hw, hty⟩ := decCV_rd_ci (erRdOK m) hcv
    simp only [k1, ne_eq, not_true_eq_false, ↓reduceIte] at hW
    simp only [defnLpFreeTyIs]
    have hle : cv.levelParams.isEmpty = decide (erRd m (q + (CI.cv + CV.lpsLen)) = 0) := by
      rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_iff, ← List.length_eq_zero_iff, hlen]
      constructor
      · intro h; exact UInt64.toNat_inj.mp (by simpa using h)
      · intro h; rw [h]; rfl
    rw [hle, hty, decE_eq, decI_beq _ _ hw ht]
    by_cases c1 : erRd m (q + (CI.cv + CV.lpsLen)) = 0 <;>
    by_cases c2 : erRd m (q + (CI.cv + CV.type)) = t <;>
    simp only [c1, c2, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      Option.some.injEq, Prod.mk.injEq] at hW <;>
    obtain ⟨hr, hm⟩ := hW <;>
    exact hres _ (by unfold decBool; rw [← hr]; simp [c1, c2]) (by rw [← hr]; simp) hm.symm
  · simp only [k1, ne_eq, not_false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨hr, hm⟩ := hW
    have hnd : defnLpFreeTyIs (some ci) (decE t) = false := by
      have : wk.toNat ≠ 1 := fun h => k1 (UInt64.toNat_inj.mp (by simpa using h))
      rcases hx with ⟨-, cv, -, rfl⟩ | ⟨h1, -⟩ | ⟨-, cv, -, rfl⟩ | ⟨-, cv, c, -, -, rfl⟩ |
        ⟨-, cv, a1, a2, a3, -, -, -, -, rfl⟩ | ⟨-, cv, a1, a2, a3, a4, a5, a6, -, -, -, -, -, -, -, rfl⟩
      all_goals first | rfl | (exact absurd h1 this)
    rw [hnd]
    exact hres false (by unfold decBool; rw [← hr]; rfl) (.inl hr.symm) hm.symm

theorem forall_call (hS : CoreS dn m a vis fe M eb) {t b : Word}
    (h : callW p n "mk_forall" [t, b] m = some (r, m')) :
    CoreRef (internE (.forallE (decE t) (decE b))) a decH dn m vis fe M eb r m' := by
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (mkForall_spec p hp.derb hp.faf hp.fap hp.fai hp.mkfa n _ t b) h
  exact mkForall_core hS t b r hW

theorem cez_erec (hk : ErecKeptOL p) {w : Word}
    (h : callW p n "const_e_zero" [w] m = some (r, m')) : erecP m' = erecP m := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (constEZero_specC p hp.lp.data.cez n _ w) h
  unfold cezW at hW
  bstep hW, h1 : callW p n "pin_word" [53] m => r₁, m₁
  bstep hW, h2 : callW p n "str_ls1" [r₁.headD 0] m₁ => r₂, m₂
  bstep hW, h3 : callW p n "intern_const" [w, r₂.headD 0] m₂ => r₃, m₃
  simp only [Option.some.injEq, Prod.mk.injEq] at hW
  rw [← hW.2, hk _ _ _ _ _ _ (by decide) h3, hk _ _ _ _ _ _ (by decide) h2,
    hk _ _ _ _ _ _ (by decide) h1]

/-- **`arrow_consts` refines `arrowConsts`** under `CoreS`, keeping the record pool. -/
@[refines ConRon.Arena.arrowConsts]
theorem arrow_call (hk : ErecKeptOL p) (hS : CoreS dn m a vis fe M eb) {x y : Word} (hx : HW x)
    (hy : HW y) (h : callW p n "arrow_consts" [x, y] m = some (r, m')) :
    CoreRef (arrowConsts (decI x) (decI y)) a decH dn m vis fe M eb r m' ∧ erecP m' = erecP m := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (arrowConsts_spec p hp.arrow n _ x y) h
  unfold arrowW at hW
  bstep hW, h1 : callW p n "const_e" [x] m => r₁, m₁
  bstep hW, h2 : callW p n "const_e" [y] m₁ => r₂, m₂
  bstep hW, h3 : callW p n "mk_forall" [r₁.headD 0, r₂.headD 0] m₂ => r₃, m₃
  simp only [Option.some.injEq, Prod.mk.injEq] at hW
  obtain ⟨hr, hm⟩ := hW
  rw [← hm]
  refine ⟨?_, by rw [hk _ _ _ _ _ _ (by decide) h3, hk _ _ _ _ _ _ (by decide) h2,
    hk _ _ _ _ _ _ (by decide) h1]⟩
  unfold arrowConsts
  have c1 := constE_call p hp.lp.data.str hS hx h1
  refine coreRef_bind c1 fun M₁ hS₁ => ?_
  have c2 := constE_call p hp.lp.data.str hS₁ hy h2
  refine coreRef_bind c2 fun M₂ hS₂ => ?_
  exact cref_head decH_head (forall_call p hp hS₂ h3) hr

/-- **`list_char_ty` refines `listCharTy`** under `CoreS`, keeping the record pool. -/
@[refines ConRon.Arena.listCharTy]
theorem lct_call (hk : ErecKeptOL p) (hS : CoreS dn m a vis fe M eb)
    (h : callW p n "list_char_ty" [] m = some (r, m')) :
    CoreRef listCharTy a decH dn m vis fe M eb r m' ∧ erecP m' = erecP m := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (listCharTy_spec p hp.lct n _) h
  unfold lctW at hW
  bstep hW, h1 : callW p n "pin_at" [7] m => r₁, m₁
  bstep hW, h2 : callW p n "const_e_zero" [r₁.headD 0] m₁ => r₂, m₂
  bstep hW, h3 : callW p n "pin_at" [10] m₂ => r₃, m₃
  bstep hW, h4 : callW p n "const_e" [r₃.headD 0] m₃ => r₄, m₄
  bstep hW, h5 : callW p n "mk_app" [r₂.headD 0, r₄.headD 0] m₄ => r₅, m₅
  simp only [Option.some.injEq, Prod.mk.injEq] at hW
  obtain ⟨hr, hm⟩ := hW
  rw [← hm]
  refine ⟨?_, by rw [hk _ _ _ _ _ _ (by decide) h5, hk _ _ _ _ _ _ (by decide) h4,
    hk _ _ _ _ _ _ (by decide) h3, cez_erec p hp hk h2, hk _ _ _ _ _ _ (by decide) h1]⟩
  unfold listCharTy pinList pinChar
  have c1 := pinAt_call p hp.lp.data.str hS (k := 7) rfl h1
  refine coreRef_bind c1 fun M₁ hS₁ => ?_
  have c2 := cez_call p hp.lp.data hS₁ c1.resOk h2
  refine coreRef_bind c2 fun M₂ hS₂ => ?_
  have c3 := pinAt_call p hp.lp.data.str hS₂ (k := 10) rfl h3
  refine coreRef_bind c3 fun M₃ hS₃ => ?_
  have c4 := constE_call p hp.lp.data.str hS₃ c3.resOk h4
  refine coreRef_bind c4 fun M₄ hS₄ => ?_
  exact cref_head decH_head (app_call p hp.lp.data.str hS₄ h5) hr

/-- **`char_of_nat_ok` refines `charOfNatOk`** under `CoreS`. -/
@[refines ConRon.Arena.charOfNatOk]
theorem con_call (hk : ErecKeptOL p) (hS : CoreS dn m a vis fe M eb) {found q : Word}
    (hdec : found ≠ 0 → ∃ ci, decCI (erecP m) q.toNat = some ci)
    (h : callW p n "char_of_nat_ok" [found, q] m = some (r, m')) :
    CoreRef (charOfNatOk (envFound m found q)) a decBool dn m vis fe M eb r m' := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (charOfNatOk_spec p hp.con n _ found q) h
  unfold conW at hW
  bstep hW, h1 : callW p n "pin_at" [1] m => r₁, m₁
  bstep hW, h2 : callW p n "pin_at" [10] m₁ => r₂, m₂
  bstep hW, h3 : callW p n "arrow_consts" [r₁.headD 0, r₂.headD 0] m₂ => r₃, m₃
  bstep hW, h4 : callW p n "defn_lp_free_ty_is" [found, q, r₃.headD 0] m₃ => r₄, m₄
  simp only [Option.some.injEq, Prod.mk.injEq] at hW
  obtain ⟨hr, hm⟩ := hW
  rw [← hm]
  unfold charOfNatOk pinNat pinChar
  have c1 := pinAt_call p hp.lp.data.str hS (k := 1) rfl h1
  refine coreRef_bind c1 fun M₁ hS₁ => ?_
  have c2 := pinAt_call p hp.lp.data.str hS₁ (k := 10) rfl h2
  refine coreRef_bind c2 fun M₂ hS₂ => ?_
  obtain ⟨c3, he3⟩ := arrow_call p hp hk hS₂ c1.resOk c2.resOk h3
  refine coreRef_bind c3 fun M₃ hS₃ => ?_
  have he : erecP m₃ = erecP m := by
    rw [he3, hk _ _ _ _ _ _ (by decide) h2, hk _ _ _ _ _ _ (by decide) h1]
  have c4 := dlft_call p hp hS₃ (fun h0 => by rw [he]; exact hdec h0) c3.resOk h4
  rw [envFound_erec he] at c4
  exact cref_head decBool_head c4 hr

/-- **`string_of_list_ok` refines `stringOfListOk`** under `CoreS`. -/
@[refines ConRon.Arena.stringOfListOk]
theorem sol_call (hk : ErecKeptOL p) (hS : CoreS dn m a vis fe M eb) {found q : Word}
    (hdec : found ≠ 0 → ∃ ci, decCI (erecP m) q.toNat = some ci)
    (h : callW p n "string_of_list_ok" [found, q] m = some (r, m')) :
    CoreRef (stringOfListOk (envFound m found q)) a decBool dn m vis fe M eb r m' := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (stringOfListOk_spec p hp.sol n _ found q) h
  unfold solW at hW
  bstep hW, h1 : callW p n "list_char_ty" [] m => r₁, m₁
  bstep hW, h2 : callW p n "pin_at" [5] m₁ => r₂, m₂
  bstep hW, h3 : callW p n "const_e" [r₂.headD 0] m₂ => r₃, m₃
  bstep hW, h4 : callW p n "mk_forall" [r₁.headD 0, r₃.headD 0] m₃ => r₄, m₄
  bstep hW, h5 : callW p n "defn_lp_free_ty_is" [found, q, r₄.headD 0] m₄ => r₅, m₅
  simp only [Option.some.injEq, Prod.mk.injEq] at hW
  obtain ⟨hr, hm⟩ := hW
  rw [← hm]
  unfold stringOfListOk pinString
  obtain ⟨c1, he1⟩ := lct_call p hp hk hS h1
  refine coreRef_bind c1 fun M₁ hS₁ => ?_
  have c2 := pinAt_call p hp.lp.data.str hS₁ (k := 5) rfl h2
  refine coreRef_bind c2 fun M₂ hS₂ => ?_
  have c3 := constE_call p hp.lp.data.str hS₂ c2.resOk h3
  refine coreRef_bind c3 fun M₃ hS₃ => ?_
  have c4 := forall_call p hp hS₃ h4
  refine coreRef_bind c4 fun M₄ hS₄ => ?_
  have he : erecP m₄ = erecP m := by
    rw [hk _ _ _ _ _ _ (by decide) h4, hk _ _ _ _ _ _ (by decide) h3,
      hk _ _ _ _ _ _ (by decide) h2, he1]
  have c5 := dlft_call p hp hS₄ (fun h0 => by rw [he]; exact hdec h0) c4.resOk h5
  rw [envFound_erec he] at c5
  exact cref_head decBool_head c5 hr

theorem env_call (hS : CoreS dn m a vis fe M eb) {w : Word} (hw : HW w)
    (h : callW p n "env_find" [w, vis] m = some (r, m')) :
    m' = m ∧ fe.find? (decI w) = envFound m (r.headD 0) (r.tail.headD 0) ∧
      (r.headD 0 ≠ 0 → ∃ ci, decCI (erecP m) (r.tail.headD 0).toNat = some ci) := by
  obtain ⟨s', rfl, hm, -, h1, h2⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (envFind_refines p hp.envrow hp.baserow hp.envfind n _ vis w hS.env hw) h
  exact ⟨hm, h1, h2⟩

/-- **`of_list_on` refines `ofListOn`** under `CoreS`: the cited `&&` chain. -/
@[refines ConRon.Arena.ofListOn]
theorem ol_call (hk : ErecKeptOL p) (hS : CoreS dn m a vis fe M eb)
    (h : callW p n "of_list_on" [vis] m = some (r, m')) :
    CoreRef (ofListOn fe) a decBool dn m vis fe M eb r m' := by
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (ofListOn_spec p hp.ol n _ vis) h
  cases n with
  | zero => simp [olW] at hW
  | succ n =>
  have hfalse : ∀ {m₁ : Mem} {a₁ : AState} {M₁ : ModeMaps}, CoreS dn m₁ a₁ vis fe M₁ eb →
      some ((0 : Word), m₁) = some (r.headD 0, s'.mem) →
      CoreRef (pure false : AM Bool) a₁ decBool dn m₁ vis fe M₁ eb r s'.mem := by
    intro m₁ a₁ M₁ hS₁ e
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨hr, rfl⟩ := e
    exact coreRef_ret hS₁ (by unfold decBool; rw [← hr]; rfl) (by unfold ResH HW; rw [← hr]; decide)
  simp only [olW] at hW
  rcases h1 : callW p n "str_table_ok" [vis] m with _ | ⟨r₁, m₁⟩ <;>
    simp only [h1, olW.k_str_table_ok, reduceCtorEq] at hW
  obtain ⟨s₁, rfl, -, hm1, hrun1, hb1⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (strTableOk_okR p hp.lp n _ a vis fe hS.pins hS.env) h1
  simp only at hm1
  have c1 : CoreRef (strTableOk fe) a decBool dn m vis fe M eb r₁ s₁.mem :=
    cref_run hrun1 (by rw [hm1]; exact coreAfter_refl hS) rfl
      (by unfold ResH HW; omega)
  unfold ofListOn
  refine coreRef_bind c1 fun M₁ hS₁ => ?_
  rw [hm1] at hW hS₁ ⊢
  by_cases t1 : r₁.headD 0 = 0
  · simp only [t1, ↓reduceIte] at hW
    have : decBool r₁ = false := by unfold decBool; rw [t1]; rfl
    rw [this]; exact hfalse hS₁ hW
  simp only [t1, ↓reduceIte] at hW
  have : decBool r₁ = true := by simp only [decBool, bne_iff_ne, ne_eq, t1, not_false_eq_true]
  rw [this]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pinStringOfList]
  rcases h2 : callW p n "pin_at" [6] m with _ | ⟨r₂, m₂⟩ <;>
    simp only [h2, olW.k_pin_at, reduceCtorEq] at hW
  have c2 := pinAt_call p hp.lp.data.str hS₁ (k := 6) rfl h2
  refine coreRef_bind c2 fun M₂ hS₂ => ?_
  rcases h3 : callW p n "env_find" [r₂.headD 0, vis] m₂ with _ | ⟨r₃, m₃⟩ <;>
    simp only [h3, olW.k_env_find, reduceCtorEq] at hW
  obtain ⟨hm3, hf3, hd3⟩ := env_call p hp hS₂ c2.resOk h3
  rw [hm3] at hW
  rcases h4 : callW p n "string_of_list_ok" [r₃.headD 0, r₃.tail.headD 0] m₂ with _ | ⟨r₄, m₄⟩ <;>
    simp only [h4, olW.k_string_of_list_ok, reduceCtorEq] at hW
  have c4 := sol_call p hp hk hS₂ hd3 h4
  rw [← hf3] at c4
  refine coreRef_bind c4 fun M₄ hS₄ => ?_
  by_cases t4 : r₄.headD 0 = 0
  · simp only [t4, ↓reduceIte] at hW
    have : decBool r₄ = false := by unfold decBool; rw [t4]; rfl
    rw [this]; exact hfalse hS₄ hW
  simp only [t4, ↓reduceIte] at hW
  have : decBool r₄ = true := by simp only [decBool, bne_iff_ne, ne_eq, t4, not_false_eq_true]
  rw [this]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pinCharOfNat]
  rcases h5 : callW p n "pin_at" [12] m₄ with _ | ⟨r₅, m₅⟩ <;>
    simp only [h5, olW.k_pin_at_2, reduceCtorEq] at hW
  have c5 := pinAt_call p hp.lp.data.str hS₄ (k := 12) rfl h5
  refine coreRef_bind c5 fun M₅ hS₅ => ?_
  rcases h6 : callW p n "env_find" [r₅.headD 0, vis] m₅ with _ | ⟨r₆, m₆⟩ <;>
    simp only [h6, olW.k_env_find_2, reduceCtorEq] at hW
  obtain ⟨hm6, hf6, hd6⟩ := env_call p hp hS₅ c5.resOk h6
  rw [hm6] at hW
  rcases h7 : callW p n "char_of_nat_ok" [r₆.headD 0, r₆.tail.headD 0] m₅ with _ | ⟨r₇, m₇⟩ <;>
    simp only [h7, olW.k_char_of_nat_ok, reduceCtorEq] at hW
  have c7 := con_call p hp hk hS₅ hd6 h7
  rw [← hf6] at c7
  refine coreRef_bind c7 fun M₇ hS₇ => ?_
  by_cases t7 : r₇.headD 0 = 0
  · simp only [t7, ↓reduceIte] at hW
    have : decBool r₇ = false := by unfold decBool; rw [t7]; rfl
    rw [this]; exact hfalse hS₇ hW
  simp only [t7, ↓reduceIte] at hW
  have : decBool r₇ = true := by simp only [decBool, bne_iff_ne, ne_eq, t7, not_false_eq_true]
  rw [this]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pinChar]
  rcases h8 : callW p n "pin_at" [10] m₇ with _ | ⟨r₈, m₈⟩ <;>
    simp only [h8, olW.k_pin_at_3, reduceCtorEq] at hW
  have c8 := pinAt_call p hp.lp.data.str hS₇ (k := 10) rfl h8
  refine coreRef_bind c8 fun M₈ hS₈ => ?_
  rcases h9 : callW p n "env_find" [r₈.headD 0, vis] m₈ with _ | ⟨r₉, m₉⟩ <;>
    simp only [h9, olW.k_env_find_3, reduceCtorEq] at hW
  obtain ⟨hm9, hf9, hd9⟩ := env_call p hp hS₈ c8.resOk h9
  rw [hm9] at hW
  rcases h10 : callW p n "char_ty_ok" [r₉.headD 0, r₉.tail.headD 0] m₈ with _ | ⟨r₁₀, m₁₀⟩ <;>
    simp only [h10, olW.k_char_ty_ok, reduceCtorEq] at hW
  simp only [Option.some.injEq, Prod.mk.injEq] at hW
  obtain ⟨hr, rfl⟩ := hW
  have c10 := charTyOk_call p hp.lp.data.str hS₈ hd9 h10
  rw [← hf9] at c10
  exact cref_head decBool_head c10 hr

end calls

end L.Arena
