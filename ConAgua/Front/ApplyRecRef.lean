module

public import ConAgua.Front.LineRefine
public import ConAgua.Verdict.FrontE
public import ConAgua.Checker.NoVerdictFns
import ConAgua.Checker.NoVerdictTree
import ConAgua.L.ModelGen
import all ConAgua.Front.Apply
import all ConAgua.Front.Line

@[expose] public section

/-!
# A name or level line, both outcomes: `apply_nstr`, `apply_nnum`, `apply_level`, `apply_str`, `apply_rec`

The name and level tables' reads and tests reject as the twin's `StateD.name`/`level` and
`freshName`/`freshLevel` do (`name_get`, `level_get`, `name_fresh`, `level_fresh`: an undefined or
rebound index is `.invalid`). Each function of a name or level line has a unified model
(`docs/design/unifiede.md`) and an error claim (`RefC`, its ok half the model's own: the ok
refinements are the `Option` models' of `StateDR.lean` and `LineRefine.lean`, through the run):
a failure of class `≠ 0` is the twin's `parseNameEntryD`/`parseLevelEntryD` failing, its index
lookups in the twin's order.
-/

open Std.WP
open scoped Lean.Order
open L.Arena
open ConRon.Arena ConRon.Arena.Frontend
open ConLeche.Frontend (NameRec LevelRec LineRec IdTable IdTable.bound_eq)

set_option experimental.vcgen true

namespace L.Front

/-! ## The unified specs of the reads and tests -/

section specs
variable (p : Prog) (hL : FrontLookups p)
include hL

theorem nameGet_specE (n : Nat) (s₀ : St) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "name_get" [i]
    ⦃fun r s' => LocEq s' s₀ ∧ s'.mem = s₀.mem ∧
       tblGetE s₀.mem NID R_UNDEFINED_NAME_INDEX i = .ok (r.headD 0);
     fun ε => closedNV p _root_.L.Checker.nvFns = true → ε.cls ≠ 0 →
       tblGetE s₀.mem NID R_UNDEFINED_NAME_INDEX i = .error ε⦄ :=
  tblGetG_specE p NID "nsp_find" _ hL.nsp_find (_root_.L.Checker.nv_mem (by decide +kernel)) _
    hL.name_get n s₀ i

theorem levelGet_specE (n : Nat) (s₀ : St) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "level_get" [i]
    ⦃fun r s' => LocEq s' s₀ ∧ s'.mem = s₀.mem ∧
       tblGetE s₀.mem LID R_UNDEFINED_LEVEL_INDEX i = .ok (r.headD 0);
     fun ε => closedNV p _root_.L.Checker.nvFns = true → ε.cls ≠ 0 →
       tblGetE s₀.mem LID R_UNDEFINED_LEVEL_INDEX i = .error ε⦄ :=
  tblGetG_specE p LID "lsp_find" _ hL.lsp_find (_root_.L.Checker.nv_mem (by decide +kernel)) _
    hL.level_get n s₀ i

theorem nameFresh_specE (n : Nat) (s₀ : St) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "name_fresh" [i]
    ⦃fun r s' => LocEq s' s₀ ∧ s'.mem = s₀.mem ∧
       tblFreshE s₀.mem NID R_NAME_INDEX_IS i = .ok (r.headD 0);
     fun ε => closedNV p _root_.L.Checker.nvFns = true → ε.cls ≠ 0 →
       tblFreshE s₀.mem NID R_NAME_INDEX_IS i = .error ε⦄ :=
  tblFreshG_specE p NID "nsp_find" _ hL.nsp_find (_root_.L.Checker.nv_mem (by decide +kernel)) _
    hL.name_fresh n s₀ i

theorem levelFresh_specE (n : Nat) (s₀ : St) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "level_fresh" [i]
    ⦃fun r s' => LocEq s' s₀ ∧ s'.mem = s₀.mem ∧
       tblFreshE s₀.mem LID R_LEVEL_INDEX_IS i = .ok (r.headD 0);
     fun ε => closedNV p _root_.L.Checker.nvFns = true → ε.cls ≠ 0 →
       tblFreshE s₀.mem LID R_LEVEL_INDEX_IS i = .error ε⦄ :=
  tblFreshG_specE p LID "lsp_find" _ hL.lsp_find (_root_.L.Checker.nv_mem (by decide +kernel)) _
    hL.level_fresh n s₀ i

end specs

/-! ## The unified models -/

/-- **`apply_nstr`'s unified model**: the reads and tests by their unified models, the interning
and the put (outside the verdict closure) lifted. -/
l_model applyNStr_specE (p : Prog) (hL : FrontLookups p)
    (hp : p.lookup "apply_nstr" = some applyNStr)
  fns [hp ↦ applyNStrE]
  specs [nameGet_specE p hL n, nameFresh_specE p hL n, callW_spec p n "intern_nstr",
    callW_spec p n "name_put"]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **`apply_nnum`'s unified model**. -/
l_model applyNNum_specE (p : Prog) (hL : FrontLookups p)
    (hp : p.lookup "apply_nnum" = some applyNNum)
  fns [hp ↦ applyNNumE]
  specs [nameGet_specE p hL n, nameFresh_specE p hL n, callW_spec p n "intern_nnum",
    callW_spec p n "name_put"]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **`apply_level`'s unified model**. -/
l_model applyLevel_specE (p : Prog) (hL : FrontLookups p)
    (hp : p.lookup "apply_level" = some applyLevel)
  fns [hp ↦ applyLevelE]
  specs [levelFresh_specE p hL n, levelGet_specE p hL n, nameGet_specE p hL n,
    callW_spec p n "intern_succ", callW_spec p n "intern_max", callW_spec p n "intern_imax",
    callW_spec p n "intern_param", callW_spec p n "level_put"]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **`apply_str`'s unified model**: the unescaping (outside the verdict closure) lifted,
`apply_nstr` by its unified model. -/
l_model applyStr_specE (p : Prog) (hL : FrontLookups p)
    (hpn : p.lookup "apply_nstr" = some applyNStr) (hp : p.lookup "apply_str" = some applyStr)
  fns [hp ↦ applyStrE]
  specs [callW_spec p n "str_put_esc", applyNStr_specE p hL hpn n]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **`apply_rec`'s unified model**: the name and level steps by their unified models. -/
l_model applyRec_specE (p : Prog) (hL : FrontLookups p)
    (hpn : p.lookup "apply_nstr" = some applyNStr) (hpu : p.lookup "apply_nnum" = some applyNNum)
    (hpl : p.lookup "apply_level" = some applyLevel) (hpt : p.lookup "apply_str" = some applyStr)
    (hp : p.lookup "apply_rec" = some applyRec)
  fns [hp ↦ applyRecE]
  specs [applyStr_specE p hL hpn hpt n, applyNNum_specE p hL hpu n, applyLevel_specE p hL hpl n]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-! ## The twin's failures -/

section twin
variable (st : StateD) (a : AState)

/-- A name entry whose prefix is unbound fails (`StateD.name`'s `.invalid`). -/
theorem nameEntry_undef (I P : Nat) (nr : NameRec)
    (hP : (∃ s, nr = .str P s) ∨ ∃ x, nr = .num P x) (h : st.names.get? P = none) :
    ∃ ce, (parseNameEntryD st I nr).run a = .error ce ∧ twinCls ce = 1 := by
  rcases hP with ⟨s, rfl⟩ | ⟨x, rfl⟩ <;> exact ⟨_, by
    simp [parseNameEntryD, StateD.name, h, fail]
    rfl, rfl⟩

/-- A name entry whose prefix is bound and whose index is bound fails (`StateD.freshName`'s
`.invalid`). -/
theorem nameEntry_rebound (I P : Nat) (nr : NameRec)
    (hP : (∃ s, nr = .str P s) ∨ ∃ x, nr = .num P x) (h : (st.names.get? P).isSome)
    (hI : (st.names.get? I).isSome) :
    ∃ ce, (parseNameEntryD st I nr).run a = .error ce ∧ twinCls ce = 1 := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
  rcases hP with ⟨s, rfl⟩ | ⟨x, rfl⟩ <;> exact ⟨_, by
    simp [parseNameEntryD, StateD.name, hv, StateD.freshName, IdTable.bound_eq, hI, fail]
    rfl, rfl⟩

/-- A level entry whose index is bound fails (`StateD.freshLevel`'s `.invalid`). -/
theorem levelEntry_rebound (I : Nat) (r : LevelRec) (hI : (st.levels.get? I).isSome) :
    ∃ ce, (parseLevelEntryD st I r).run a = .error ce ∧ twinCls ce = 1 :=
  ⟨_, by
    simp [parseLevelEntryD, StateD.freshLevel, IdTable.bound_eq, hI, fail]
    rfl, rfl⟩

/-- A level entry with a fresh index fails at its first table read that misses, in the twin's
order. -/
theorem levelEntry_read (I : Nat) (r : LevelRec) (hI : st.levels.get? I = none)
    (hr : (∃ u, r = .succ u ∧ st.levels.get? u = none) ∨
      (∃ u v, (r = .max u v ∨ r = .imax u v) ∧
        (st.levels.get? u = none ∨ ((st.levels.get? u).isSome ∧ st.levels.get? v = none))) ∨
      (∃ u, r = .param u ∧ st.names.get? u = none)) :
    ∃ ce, (parseLevelEntryD st I r).run a = .error ce ∧ twinCls ce = 1 := by
  rcases hr with ⟨u, rfl, hu⟩ | ⟨u, v, hr, hu | ⟨hu, hv⟩⟩ | ⟨u, rfl, hu⟩
  · exact ⟨_, by
      simp [parseLevelEntryD, StateD.freshLevel, IdTable.bound_eq, hI, StateD.level, hu, fail]
      rfl, rfl⟩
  · rcases hr with rfl | rfl <;> exact ⟨_, by
      simp [parseLevelEntryD, StateD.freshLevel, IdTable.bound_eq, hI, StateD.level, hu, fail]
      rfl, rfl⟩
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hu
    rcases hr with rfl | rfl <;> exact ⟨_, by
      simp [parseLevelEntryD, StateD.freshLevel, IdTable.bound_eq, hI, StateD.level, hw, hv,
        fail]
      rfl, rfl⟩
  · exact ⟨_, by
      simp [parseLevelEntryD, StateD.freshLevel, IdTable.bound_eq, hI, StateD.name, hu, fail]
      rfl, rfl⟩

end twin

/-! ## The claims -/

/-- A model value whose errors are all of class `0` claims nothing. -/
theorem refC_cls0 {α β : Type} {G : Prop} {x : Except Err α} {T : AM β} {a : AState}
    (h : ∀ e, x = .error e → e.cls = 0) : RefC G x (fun _ => True) (ErrClaim T a) := by
  cases x with
  | ok v => trivial
  | error e => exact fun _ => ErrClaim.of_cls0 (h e rfl)

/-- A lifted `Option` model fails with class `0`. -/
theorem liftE_cls0 {α : Type} {o : Option α} {e : Err} (h : liftE o = .error e) : e.cls = 0 := by
  cases o <;> simp [liftE] at h; subst h; rfl

section claims
variable (p : Prog) (n : Nat) {m : Mem} {st : StateD} (hD : StateDR m st) (a : AState)
include hD

/-- **`apply_nstr`'s and `apply_nnum`'s failures**: a reject is the twin's name entry failing at
its prefix read or its index test. -/
theorem applyNStr_ref (i pre o l : Word) (nr : NameRec)
    (hnr : (∃ s, nr = .str pre.toNat s) ∨ ∃ x, nr = .num pre.toNat x) :
    RefC (closedNV p _root_.L.Checker.nvFns = true) (applyNStrE p n m i pre o l) (fun _ => True)
      (ErrClaim (parseNameEntryD st i.toNat nr) a) := by
  cases n with
  | zero => exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n =>
  simp only [applyNStrE]
  rcases h1 : tblGetE m NID R_UNDEFINED_NAME_INDEX pre with e1 | q
  · rw [applyNStrE.k_name_get.none]
    intro _ hk
    obtain ⟨rfl, hg⟩ := hD.names.getE_rej m NID st.names h1 hk
    exact nameEntry_undef st a _ _ nr hnr hg
  obtain ⟨hok, -⟩ := tblGetE_ok h1
  simp only [applyNStrE.k_name_get]
  rcases h2 : tblFreshE m NID R_NAME_INDEX_IS i with e2 | z
  · rw [applyNStrE.k_name_fresh.none]
    intro _ hk
    obtain ⟨rfl, hb⟩ := hD.names.freshE_rej m NID st.names h2 hk
    exact nameEntry_rebound st a _ _ nr hnr (by rw [(hD.names.read m NID st.names pre hok).1]; rfl) hb
  simp only [applyNStrE.k_name_fresh]
  refine refC_cls0 fun e he => ?_
  rcases h3 : liftE (callW p n "intern_nstr" [q, o, l] m) with e3 | ⟨r, m₁⟩
  · rw [h3, applyNStrE.k_intern_nstr.none] at he; cases he; exact liftE_cls0 h3
  rw [h3] at he
  simp only [applyNStrE.k_intern_nstr] at he
  split at he
  · cases he; rfl
  rcases h4 : liftE (callW p n "name_put" [i, r.headD 0] m₁) with e4 | ⟨r4, m₄⟩
  · rw [h4, applyNStrE.k_name_put.none] at he; cases he; exact liftE_cls0 h4
  · rw [h4] at he; simp [applyNStrE.k_name_put] at he

end claims

end L.Front
