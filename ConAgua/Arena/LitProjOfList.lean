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
  leaf : InferLeafProg p
  dlft : p.lookup "defn_lp_free_ty_is" = some defnLpFreeTyIsL
  arrow : p.lookup "arrow_consts" = some arrowConstsL
  lct : p.lookup "list_char_ty" = some listCharTyL
  con : p.lookup "char_of_nat_ok" = some charOfNatOkL
  sol : p.lookup "string_of_list_ok" = some stringOfListOkL
  ol : p.lookup "of_list_on" = some ofListOnL
  sole : p.lookup "str_of_list_expand" = some strOfListExpandL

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
    simp only [c1, c2, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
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

end calls

end L.Arena
