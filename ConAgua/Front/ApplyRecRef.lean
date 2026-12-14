module

public import ConAgua.Front.Line
public import ConAgua.Front.StateDR
public import ConAgua.Arena.Verdict
public import ConAgua.Checker.NoVerdictFns
import ConAgua.Front.UnescapeLink
import ConAgua.Arena.IWFrame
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
open ConAgua.Front.FieldsLink (StrR RecR NameR PlR ItemR)
open L.Front.Fields (Fld NONE)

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
    obtain ⟨rfl, hg, -⟩ := hD.names.getE_rej m NID st.names h1 hk
    exact nameEntry_undef st a _ _ nr hnr hg
  obtain ⟨hok, -⟩ := tblGetE_ok h1
  simp only [applyNStrE.k_name_get]
  rcases h2 : tblFreshE m NID R_NAME_INDEX_IS i with e2 | z
  · rw [applyNStrE.k_name_fresh.none]
    intro _ hk
    obtain ⟨rfl, hb, -⟩ := hD.names.freshE_rej m NID st.names h2 hk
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

theorem applyNNum_ref (i pre x : Word) (nr : NameRec)
    (hnr : (∃ s, nr = .str pre.toNat s) ∨ ∃ x, nr = .num pre.toNat x) :
    RefC (closedNV p _root_.L.Checker.nvFns = true) (applyNNumE p n m i pre x) (fun _ => True)
      (ErrClaim (parseNameEntryD st i.toNat nr) a) := by
  cases n with
  | zero => exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n =>
  simp only [applyNNumE]
  rcases h1 : tblGetE m NID R_UNDEFINED_NAME_INDEX pre with e1 | q
  · rw [applyNNumE.k_name_get.none]
    intro _ hk
    obtain ⟨rfl, hg, -⟩ := hD.names.getE_rej m NID st.names h1 hk
    exact nameEntry_undef st a _ _ nr hnr hg
  obtain ⟨hok, -⟩ := tblGetE_ok h1
  simp only [applyNNumE.k_name_get]
  rcases h2 : tblFreshE m NID R_NAME_INDEX_IS i with e2 | z
  · rw [applyNNumE.k_name_fresh.none]
    intro _ hk
    obtain ⟨rfl, hb, -⟩ := hD.names.freshE_rej m NID st.names h2 hk
    exact nameEntry_rebound st a _ _ nr hnr (by rw [(hD.names.read m NID st.names pre hok).1]; rfl) hb
  simp only [applyNNumE.k_name_fresh]
  refine refC_cls0 fun e he => ?_
  rcases h3 : liftE (callW p n "intern_nnum" [q, x] m) with e3 | ⟨r, m₁⟩
  · rw [h3, applyNNumE.k_intern_nnum.none] at he; cases he; exact liftE_cls0 h3
  rw [h3] at he
  simp only [applyNNumE.k_intern_nnum] at he
  split at he
  · cases he; rfl
  rcases h4 : liftE (callW p n "name_put" [i, r.headD 0] m₁) with e4 | ⟨r4, m₄⟩
  · rw [h4, applyNNumE.k_name_put.none] at he; cases he; exact liftE_cls0 h4
  · rw [h4] at he; simp [applyNNumE.k_name_put] at he

omit hD in
/-- `apply_level`'s tail after the reads: the interning and the put fail with class `0`. -/
theorem applyLevelE_tail (i : Word) (o : Option (List Word × Mem)) (e : Err)
    (he : applyLevelE.k_intern_succ p n i (liftE o) = .error e) : e.cls = 0 := by
  rcases o with _ | ⟨r, m₁⟩
  · cases he; rfl
  simp only [liftE_some, applyLevelE.k_intern_succ, applyLevelE.j1] at he
  split at he
  · cases he; rfl
  rcases h4 : liftE (callW p n "level_put" [i, r.headD 0] m₁) with e4 | ⟨r4, m₄⟩
  · rw [h4, applyLevelE.k_level_put.none] at he; cases he; exact liftE_cls0 h4
  · rw [h4] at he; simp [applyLevelE.k_level_put] at he

/-- **`apply_level`'s failures**: a reject is the twin's level entry failing at its index test or
at its first read that misses (`levelRecW`: the record of kind `k`). -/
theorem applyLevel_ref (i k a' c : Word) :
    RefC (closedNV p _root_.L.Checker.nvFns = true) (applyLevelE p n m i k a' c) (fun _ => True)
      (ErrClaim (parseLevelEntryD st i.toNat (levelRecW k a' c)) a) := by
  cases n with
  | zero => exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n =>
  simp only [applyLevelE]
  rcases h1 : tblFreshE m LID R_LEVEL_INDEX_IS i with e1 | z
  · rw [applyLevelE.k_level_fresh.none]
    intro _ hk
    obtain ⟨rfl, hb, -⟩ := hD.levels.freshE_rej m LID st.levels h1 hk
    exact levelEntry_rebound st a _ _ hb
  have hI := hD.levels.fresh m LID st.levels i (tblFreshE_ok h1)
  simp only [applyLevelE.k_level_fresh]
  -- a read that misses, the twin's first
  have rd : ∀ (k' : Word) (rj : Word) (b' : ArrId) (x : Word) (e : Err),
      (rj = R_UNDEFINED_LEVEL_INDEX ∧ b' = LID ∨ rj = R_UNDEFINED_NAME_INDEX ∧ b' = NID) →
      tblGetE m b' rj x = .error e → e.cls ≠ 0 →
      (e.cls = 1 ∧ (b' = LID → st.levels.get? x.toNat = none) ∧ (b' = NID → st.names.get? x.toNat = none)) := by
    intro k' rj b' x e hb he hk
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨rfl, hg, -⟩ := hD.levels.getE_rej m LID st.levels he hk
      exact ⟨rfl, fun _ => hg, fun h => absurd h (by decide)⟩
    · obtain ⟨rfl, hg, -⟩ := hD.names.getE_rej m NID st.names he hk
      exact ⟨rfl, fun h => absurd h (by decide), fun _ => hg⟩
  by_cases k1 : k = 1
  · simp only [k1, ↓reduceIte]
    rcases h2 : tblGetE m LID R_UNDEFINED_LEVEL_INDEX a' with e2 | u
    · rw [applyLevelE.k_level_get.none]
      intro _ hk
      obtain ⟨hc, hg, -⟩ := rd 1 _ _ _ _ (.inl ⟨rfl, rfl⟩) h2 hk
      rw [hc]
      exact levelEntry_read st a _ _ hI (.inl ⟨_, by simp [levelRecW], hg rfl⟩)
    exact refC_cls0 fun e he => applyLevelE_tail p n i _ e he
  by_cases k2 : k = 2
  · simp only [k2, ↓reduceIte]
    rcases h2 : tblGetE m LID R_UNDEFINED_LEVEL_INDEX a' with e2 | u
    · rw [applyLevelE.k_level_get_2.none]
      intro _ hk
      obtain ⟨hc, hg, -⟩ := rd 1 _ _ _ _ (.inl ⟨rfl, rfl⟩) h2 hk
      rw [hc]
      exact levelEntry_read st a _ _ hI (.inr (.inl ⟨a'.toNat, c.toNat, .inl (by simp [levelRecW]), .inl (hg rfl)⟩))
    obtain ⟨hok, -⟩ := tblGetE_ok h2
    simp only [applyLevelE.k_level_get_2]
    rcases h3 : tblGetE m LID R_UNDEFINED_LEVEL_INDEX c with e3 | v
    · rw [applyLevelE.k_level_get_3.none]
      intro _ hk
      obtain ⟨hc, hg, -⟩ := rd 1 _ _ _ _ (.inl ⟨rfl, rfl⟩) h3 hk
      rw [hc]
      exact levelEntry_read st a _ _ hI (.inr (.inl ⟨a'.toNat, c.toNat, .inl (by simp [levelRecW]),
        .inr ⟨by rw [(hD.levels.read m LID st.levels a' hok).1]; rfl, hg rfl⟩⟩))
    exact refC_cls0 fun e he => applyLevelE_tail p n i _ e he
  by_cases k3 : k = 3
  · simp only [k3, ↓reduceIte]
    rcases h2 : tblGetE m LID R_UNDEFINED_LEVEL_INDEX a' with e2 | u
    · rw [applyLevelE.k_level_get_4.none]
      intro _ hk
      obtain ⟨hc, hg, -⟩ := rd 1 _ _ _ _ (.inl ⟨rfl, rfl⟩) h2 hk
      rw [hc]
      exact levelEntry_read st a _ _ hI (.inr (.inl ⟨a'.toNat, c.toNat, .inr (by simp [levelRecW]), .inl (hg rfl)⟩))
    obtain ⟨hok, -⟩ := tblGetE_ok h2
    simp only [applyLevelE.k_level_get_4]
    rcases h3 : tblGetE m LID R_UNDEFINED_LEVEL_INDEX c with e3 | v
    · rw [applyLevelE.k_level_get_5.none]
      intro _ hk
      obtain ⟨hc, hg, -⟩ := rd 1 _ _ _ _ (.inl ⟨rfl, rfl⟩) h3 hk
      rw [hc]
      exact levelEntry_read st a _ _ hI (.inr (.inl ⟨a'.toNat, c.toNat, .inr (by simp [levelRecW]),
        .inr ⟨by rw [(hD.levels.read m LID st.levels a' hok).1]; rfl, hg rfl⟩⟩))
    exact refC_cls0 fun e he => applyLevelE_tail p n i _ e he
  by_cases k4 : k = 4
  · simp only [k4, ↓reduceIte]
    rcases h2 : tblGetE m NID R_UNDEFINED_NAME_INDEX a' with e2 | u
    · rw [applyLevelE.k_name_get.none]
      intro _ hk
      obtain ⟨hc, -, hg⟩ := rd 1 _ _ _ _ (.inr ⟨rfl, rfl⟩) h2 hk
      rw [hc]
      exact levelEntry_read st a _ _ hI (.inr (.inr ⟨_, by simp [levelRecW], hg rfl⟩))
    exact refC_cls0 fun e he => applyLevelE_tail p n i _ e he
  · simp only [k1, k2, k3, k4, ↓reduceIte]
    exact fun _ hk => absurd rfl hk

/-- **`apply_str`'s failures**: `apply_nstr`'s, on the memory after the unescaping (which writes
only the pool, so the tables are the same). -/
theorem applyStr_ref (hS : ScanLookups p) (b : ByteArray) (h64 : System.Platform.numBits = 64)
    (hsize : b.size < 2 ^ 63) (hm : m.arr8 IN = b.data) (hpool : PoolOK m) (idx a' c d : Word)
    (S : String) (hStr : c ≠ 0 → StrR b c d S) (nr : NameRec)
    (hnr : (∃ s, nr = .str a'.toNat s) ∨ ∃ x, nr = .num a'.toNat x) :
    RefC (closedNV p _root_.L.Checker.nvFns = true) (applyStrE p n m idx a' c d) (fun _ => True)
      (ErrClaim (parseNameEntryD st idx.toNat nr) a) := by
  cases n with
  | zero => exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n =>
  simp only [applyStrE]
  split
  · exact fun _ hk => absurd rfl hk
  rename_i hc0
  rcases h1 : callW p n "str_put_esc" [c, d] m with _ | ⟨r, m₁⟩
  · rw [liftE_none, applyStrE.k_str_put_esc.none]; exact fun _ hk => absurd Err.cls_oob hk
  rw [liftE_some]
  obtain ⟨s1, rfl, -, -, hW⟩ := triple_of_callW (L.Front.Unescape.strPutEsc_specW p b.data
    (hS.get "byte_in") (hS.get "hex_val") (hS.get "hex4") (hS.get "esc_sur") (hS.get "esc_one")
    (hS.get "utf8_put") (hS.get "str_put_esc") n ⟨m, Locals.init []⟩ hm c d) h1
  obtain ⟨hg, -, -⟩ := ConAgua.Front.UnescapeLink.strPutEsc_link h64 b hsize m s1.mem hpool c d S
    (hStr hc0) _ hW
  have hD₁ := hD.frame (grows_frame _ _ hg) (by tapart) (by tapart)
  simp only [applyStrE.k_str_put_esc]
  split
  · exact fun _ hk => absurd rfl hk
  split
  · exact fun _ hk => absurd rfl hk
  have hN := applyNStr_ref p n hD₁ a idx a' (r.headD 0) (r.tail.headD 0) nr hnr
  rcases h2 : applyNStrE p n s1.mem idx a' (r.headD 0) (r.tail.headD 0) with e2 | ⟨z, m₂⟩
  · rw [h2] at hN; rw [applyStrE.k_apply_nstr.none]; exact hN
  · simp only [applyStrE.k_apply_nstr]; split <;> trivial

/-- **`apply_rec`'s failures**: on fields `f` that con-leche's scanner relates to the record `r`
(`RecR`), a reject is the twin's `applyRecord` failing on `r`. -/
theorem applyRec_ref (hS : ScanLookups p) (b : ByteArray) (h64 : System.Platform.numBits = 64)
    (hsize : b.size < 2 ^ 63) (hm : m.arr8 IN = b.data) (hpool : PoolOK m) (f : Fld) (r : LineRec)
    (hRec : f.pl ≠ 0 → RecR b r f) :
    RefC (closedNV p _root_.L.Checker.nvFns = true) (applyRecE p n m f.pl f.idx f.a f.c f.d)
      (fun _ => True) (ErrClaim (applyRecord st r) a) := by
  cases n with
  | zero => exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n =>
  simp only [applyRecE]
  split
  · exact fun _ hk => absurd rfl hk
  rename_i hpl0
  have hRR := hRec hpl0
  split
  · trivial
  split
  · exact fun _ hk => absurd (by decide) hk
  rename_i hpl7 hnone
  simp only [not_or] at hnone
  obtain ⟨hidx, ha⟩ := hnone
  -- the name steps' claims, as the record's
  have nm : ∀ (I : Nat) (nr : NameRec) (x : Except Err (Word × Mem)), f.idx.toNat = I →
      RefC (closedNV p _root_.L.Checker.nvFns = true) x (fun _ => True)
        (ErrClaim (parseNameEntryD st f.idx.toNat nr) a) →
      RefC (closedNV p _root_.L.Checker.nvFns = true) (applyRecE.k_apply_str p x) (fun _ => True)
        (ErrClaim (applyRecord st (.name I nr)) a) := by
    intro I nr x hI h
    subst hI
    cases x with
    | error e => exact fun hG => ErrClaim.bind_left (h hG)
    | ok v => trivial
  split
  · -- a `str` name
    rename_i hpl1
    rcases r with ⟨I, (⟨P, S⟩ | ⟨P, N⟩)⟩ | ⟨_, (_ | ⟨_, _⟩ | ⟨_, _⟩ | _)⟩ | _ | _ | _ | _ <;>
      simp only [RecR, PlR, NameR] at hRR
    · obtain ⟨hI, -, hP, hStr⟩ := hRR
      exact nm I _ _ (hI hidx) (applyStr_ref p n hD a hS b h64 hsize hm hpool _ _ _ _ S hStr _
        (.inl ⟨S, by rw [hP ha]⟩))
    all_goals simp_all
  rename_i hpl1
  split
  · exact fun _ hk => absurd (by decide) hk
  rename_i hcn
  split
  · -- a `num` name
    rename_i hpl2
    rcases r with ⟨I, (⟨P, S⟩ | ⟨P, N⟩)⟩ | ⟨_, (_ | ⟨_, _⟩ | ⟨_, _⟩ | _)⟩ | _ | _ | _ | _ <;>
      simp only [RecR, PlR, NameR] at hRR
    · exact absurd (hRR.2.1.symm.trans hpl2) (by decide)
    · obtain ⟨hI, -, hP, -⟩ := hRR
      exact nm I _ _ (hI hidx) (applyNNum_ref p n hD a _ _ _ _ (.inr ⟨N, by rw [hP ha]⟩))
    all_goals simp_all
  · -- a level
    rename_i hpl2
    have hL := applyLevel_ref p n hD a f.idx (f.pl - 2) f.a f.c
    -- the level step's claim, as the record's
    have lv : ∀ (I : Nat) (lr : LevelRec), f.idx.toNat = I → levelRecW (f.pl - 2) f.a f.c = lr →
        RefC (closedNV p _root_.L.Checker.nvFns = true)
          (applyRecE.k_apply_str p (applyLevelE p n m f.idx (f.pl - 2) f.a f.c)) (fun _ => True)
          (ErrClaim (applyRecord st (.level I lr)) a) := by
      intro I lr hI hk
      subst hI hk
      cases hx : applyLevelE p n m f.idx (f.pl - 2) f.a f.c with
      | error e => rw [hx] at hL; exact fun hG => ErrClaim.bind_left (hL hG)
      | ok v => trivial
    rcases r with ⟨_, (⟨_, _⟩ | ⟨_, _⟩)⟩ | ⟨I, (U | ⟨U, V⟩ | ⟨U, V⟩ | U)⟩ | _ | _ | _ | _ <;>
      simp only [RecR, PlR, NameR] at hRR
    · simp_all
    · simp_all
    · obtain ⟨hI, hp, hU⟩ := hRR
      exact lv I _ (hI hidx) (by rw [hp]; show LevelRec.succ f.a.toNat = _; rw [hU ha])
    · obtain ⟨hI, hp, hU, hV⟩ := hRR
      have hc : f.c ≠ NONE := fun h' => hcn ⟨h', .inr (.inl hp)⟩
      exact lv I _ (hI hidx) (by rw [hp]; show LevelRec.max f.a.toNat f.c.toNat = _; rw [hU ha, hV hc])
    · obtain ⟨hI, hp, hU, hV⟩ := hRR
      have hc : f.c ≠ NONE := fun h' => hcn ⟨h', .inr (.inr hp)⟩
      exact lv I _ (hI hidx) (by rw [hp]; show LevelRec.imax f.a.toNat f.c.toNat = _; rw [hU ha, hV hc])
    · obtain ⟨hI, hp, hU⟩ := hRR
      exact lv I _ (hI hidx) (by rw [hp]; show LevelRec.param f.a.toNat = _; rw [hU ha])
    all_goals simp_all

end claims

end L.Front
