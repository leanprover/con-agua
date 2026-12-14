module

public import ConAgua.Front.Line
public import ConAgua.Front.StateDR
public import ConAgua.Arena.Verdict
public import ConAgua.Checker.NoVerdictFns
public import ConAgua.Front.FrontPreOK1
import ConAgua.Front.LineRefine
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
rebound index is `.invalid`). Each function of a name or level line has one model, a unified one
(`docs/design/unifiede.md`), and one refinement for both outcomes (`RefE`): an ok run is the twin's
ok run with the memory related to its states after (`EntryPost`, `NStrPost`, `RecPost`), a failure
of class `≠ 0` is the twin's `parseNameEntryD`/`parseLevelEntryD`/`applyRecord` failing, its index
lookups in the twin's order.

A callee outside the verdict closure is lifted by its `Option` model (`nninternW`, `tblPutW`, …);
where that spec needs a fact of the caller's state (the slice of `intern_nstr` in the pool, the input
bytes of `str_put_esc`) it is read through its run (`callW`) and the refinement applies the spec
(`triple_of_callW`), so that the callers' models need no precondition.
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
(through its run) and the put (by its `Option` model) lifted. -/
l_model applyNStr_specE (p : Prog) (hL : FrontLookups p)
    (hp : p.lookup "apply_nstr" = some applyNStr)
  fns [hp ↦ applyNStrE]
  specs [nameGet_specE p hL n, nameFresh_specE p hL n, callW_spec p n "intern_nstr",
    namePut_spec p hL n]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **`apply_nnum`'s unified model**. -/
l_model applyNNum_specE (p : Prog) (hL : FrontLookups p)
    (hp : p.lookup "apply_nnum" = some applyNNum)
  fns [hp ↦ applyNNumE]
  specs [nameGet_specE p hL n, nameFresh_specE p hL n,
    internNNum_spec p hL.nnum_find hL.nnum_push hL.intern_nnum n, namePut_spec p hL n]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **`apply_level`'s unified model**. -/
l_model applyLevel_specE (p : Prog) (hL : FrontLookups p)
    (hp : p.lookup "apply_level" = some applyLevel)
  fns [hp ↦ applyLevelE]
  specs [levelFresh_specE p hL n, levelGet_specE p hL n, nameGet_specE p hL n,
    internSucc_spec p hL.succ_find hL.succ_push hL.intern_succ n,
    internMax_spec p hL.max_find hL.max_push hL.intern_max n,
    internImax_spec p hL.imax_find hL.imax_push hL.intern_imax n,
    internParam_spec p hL.param_find hL.param_push hL.intern_param n, levelPut_spec p hL n]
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

/-! ## What an entry leaves -/

/-- **After a name or level entry**: the memory `v.2` is related to the twin's arena state `a'` by
`ArenaD` and to its parse state `st'` by `StateDR`, the mode is kept, and `DECL`, `DLP` are
unchanged (`DK`). -/
structure EntryPost (m : Mem) (v : Word × Mem) (st' : StateD) (a' : AState) : Prop where
  arena : ArenaD v.2 a'
  state : StateDR v.2 st'
  mode : ModeOK v.2
  dk : DK m v.2

/-- **After a `str` name entry**: `EntryPost`, and when the `nstr` counts (`CTL[36]`, `CTL[37]`) are
unchanged the node existed: the twin's arena state is the one before (`a`) and the memory moved
only in the name table. -/
structure NStrPost (m : Mem) (a : AState) (v : Word × Mem) (st' : StateD) (a' : AState) : Prop
    extends EntryPost m v st' a' where
  hit : rdW (v.2.arr64 CTL) 36 = rdW (m.arr64 CTL) 36 → rdW (v.2.arr64 CTL) 37 = rdW (m.arr64 CTL) 37 →
    a' = a ∧ MemFrame [NID, spArr NID] [szC NID, (spS NID).cs + 1] m v.2

/-- The parse state of a line's record: con-ron's `applyRecord` returns it on the left. -/
def LeftR (m : Mem) : StateD ⊕ RecordVerdict → Prop
  | .inl st' => StateDR m st'
  | .inr _ => False

/-- **After a name, level or header line** (`apply_rec`): as `EntryPost`, the parse state the one
`applyRecord` returns (`LeftR`). -/
structure RecPost (m : Mem) (v : Word × Mem) (y : StateD ⊕ RecordVerdict) (a' : AState) : Prop where
  arena : ArenaD v.2 a'
  state : LeftR v.2 y
  mode : ModeOK v.2
  dk : DK m v.2

/-! ## The ok ends of an entry -/

section finish
variable {m : Mem} {a : AState} {st : StateD} (hD : StateDR m st) (hmode : ModeOK m)
include hD hmode

/-- **The ok end of a name entry**: the interning `x` succeeded at `w` into `m₁`, `NID[i]` was
written; the twin's entry runs to the name table with `i` bound to the node. -/
theorem nameEntryFinish {A : List TieredArray} {C : List Word} (i w : Word) (nr : NameRec) (x : AM NIdx)
    (m₁ m₂ : Mem) (hX : parseNameEntryD st i.toNat nr =
      (x >>= fun h => pure { st with names := st.names.insert i.toNat h }))
    (hok : AM.ok x a) (hR₁ : ArenaD m₁ (AM.st x a)) (hres : AM.res x a = decI w)
    (hf : MemFrame A C m m₁) (hn : (NID : TieredArray) ∉ A) (hl : (LID : TieredArray) ∉ A)
    (he : (EID : TieredArray) ∉ A) (hp : tblPutW m₁ NID i w = some m₂) (hw : HW w)
    (hd : (DECL : TieredArray) ∉ A := by tapart) (hq : (DLP : TieredArray) ∉ A := by tapart)
    (hs : ∀ x ∈ A, x ∉ idArrs := by tctl) (hc : ∀ x ∈ C, x ∉ idCtl := by tctl)
    (h0 : (0 : Word) ∉ C := by t01) (h1 : (1 : Word) ∉ C := by t01) (z : Word) :
    (parseNameEntryD st i.toNat nr).run a =
        .ok ({ st with names := st.names.insert i.toNat (AM.res x a) }, AM.st x a) ∧
      EntryPost m (z, m₂) { st with names := st.names.insert i.toNat (AM.res x a) } (AM.st x a) := by
  have hfp := tblPutW_frame (.inl rfl) hp
  refine ⟨by rw [hX, StateT.run_bind, AM.run_of_ok x a hok]; rfl,
    ArenaD.putT _ _ _ hR₁ NID (.inl rfl) _ _ hp, ?_,
    MemFrame.modeOK hfp (h := MemFrame.modeOK hf h0 h1 hmode),
    (DK.ofFrame hf hd hq).trans (DK.ofFrame hfp (by decide) (by decide))⟩
  rw [hres]
  exact hD.putName hf hn hl i w hp hw _ (fun j => IdTable.get?_insert _ _ _ _) rfl rfl he rfl hd hq
    hs hc

/-- **The ok end of a level entry**, as `nameEntryFinish`. -/
theorem levelEntryFinish {A : List TieredArray} {C : List Word} (i w : Word) (r : LevelRec) (x : AM LIdx)
    (m₁ m₂ : Mem) (hX : parseLevelEntryD st i.toNat r =
      (x >>= fun l => pure { st with levels := st.levels.insert i.toNat l }))
    (hok : AM.ok x a) (hR₁ : ArenaD m₁ (AM.st x a)) (hres : AM.res x a = decI w)
    (hf : MemFrame A C m m₁) (hn : (NID : TieredArray) ∉ A) (hl : (LID : TieredArray) ∉ A)
    (he : (EID : TieredArray) ∉ A) (hp : tblPutW m₁ LID i w = some m₂) (hw : HW w)
    (hd : (DECL : TieredArray) ∉ A := by tapart) (hq : (DLP : TieredArray) ∉ A := by tapart)
    (hs : ∀ x ∈ A, x ∉ idArrs := by tctl) (hc : ∀ x ∈ C, x ∉ idCtl := by tctl)
    (h0 : (0 : Word) ∉ C := by t01) (h1 : (1 : Word) ∉ C := by t01) (z : Word) :
    (parseLevelEntryD st i.toNat r).run a =
        .ok ({ st with levels := st.levels.insert i.toNat (AM.res x a) }, AM.st x a) ∧
      EntryPost m (z, m₂) { st with levels := st.levels.insert i.toNat (AM.res x a) } (AM.st x a) := by
  have hfp := tblPutW_frame (.inr (.inl rfl)) hp
  refine ⟨by rw [hX, StateT.run_bind, AM.run_of_ok x a hok]; rfl,
    ArenaD.putT _ _ _ hR₁ LID (.inr (.inl rfl)) _ _ hp, ?_,
    MemFrame.modeOK hfp (h := MemFrame.modeOK hf h0 h1 hmode),
    (DK.ofFrame hf hd hq).trans (DK.ofFrame hfp (by decide) (by decide))⟩
  rw [hres]
  exact hD.putLevel hf hn hl i w hp hw _ (fun j => IdTable.get?_insert _ _ _ _) rfl rfl he rfl hd hq
    hs hc

end finish

/-! ## The refinements -/

/-- A model value whose errors are all of class `0` claims nothing. -/
theorem refC_cls0 {α β : Type} {G : Prop} {x : Except Err α} {T : AM β} {a : AState}
    (h : ∀ e, x = .error e → e.cls = 0) : RefC G x (fun _ => True) (ErrClaim T a) := by
  cases x with
  | ok v => trivial
  | error e => exact fun _ => ErrClaim.of_cls0 (h e rfl)

/-- A lifted `Option` model fails with class `0`. -/
theorem liftE_cls0 {α : Type} {o : Option α} {e : Err} (h : liftE o = .error e) : e.cls = 0 := by
  cases o <;> simp [liftE] at h; subst h; rfl

section refs
variable (p : Prog) (n : Nat) {m : Mem} {st : StateD} (hD : StateDR m st)
  (a : AState) (hR : ArenaD m a) (hmode : ModeOK m)
include hD hR hmode

/-- **`apply_nstr(i, pre, o, l)` refines `parseNameEntryD st i (.str pre s)`, both outcomes**, for
the string `s` whose bytes the pool slice `(o, l)` holds: an ok run ends as `NStrPost`, a reject is
the twin's name entry failing at its prefix read or its index test. -/
@[refines_part ConRon.Arena.Frontend.parseNameEntryD "str"]
theorem applyNStr_ref (hL : FrontLookups p) (i pre o l : Word) (s : String) (hq : SliceOK m o l)
    (hk : sliceL (vpool m) o.toNat l.toNat = strWords s) :
    RefE (closedNV p _root_.L.Checker.nvFns = true) (applyNStrE p n m i pre o l)
      (parseNameEntryD st i.toNat (.str pre.toNat s)) a (NStrPost m a) := by
  cases n with
  | zero => exact RefE.of_cls0 Err.cls_outOfFuel
  | succ n =>
  simp only [applyNStrE]
  rcases h1 : tblGetE m NID R_UNDEFINED_NAME_INDEX pre with e1 | q
  · rw [applyNStrE.k_name_get.none]
    intro _ hk
    obtain ⟨rfl, hg, -⟩ := hD.names.getE_rej m NID st.names h1 hk
    exact nameEntry_undef st a _ _ _ (.inl ⟨s, rfl⟩) hg
  obtain ⟨hok, rfl⟩ := tblGetE_ok h1
  simp only [applyNStrE.k_name_get]
  rcases h2 : tblFreshE m NID R_NAME_INDEX_IS i with e2 | z
  · rw [applyNStrE.k_name_fresh.none]
    intro _ hk
    obtain ⟨rfl, hb, -⟩ := hD.names.freshE_rej m NID st.names h2 hk
    exact nameEntry_rebound st a _ _ _ (.inl ⟨s, rfl⟩)
      (by rw [(hD.names.read m NID st.names pre hok).1]; rfl) hb
  have hfr := tblFreshE_ok h2
  simp only [applyNStrE.k_name_fresh]
  rcases h3 : callW p n "intern_nstr" [tblW m NID pre, o, l] m with _ | ⟨r, m₁⟩
  · rw [liftE_none, applyNStrE.k_intern_nstr.none]; exact RefE.of_cls0 Err.cls_oob
  rw [liftE_some]
  have hps := hR.1.lit.1.cap
  have htp := hR.1.lit.1.top
  obtain ⟨s1, rfl, -, hI⟩ := triple_of_callW (internNStr_spec p hL.lit_hash hL.limbs_eq
    hL.nstr_match hL.nstr_find hL.nstr_push hL.intern_nstr n ⟨m, Locals.init []⟩ _ o l (show pcap m < 2 ^ 64 by omega)
    (show o.toNat + l.toNat ≤ pcap m by simp only [SliceOK] at hq; omega)) h3
  simp only [applyNStrE.k_intern_nstr]
  split
  · exact RefE.of_cls0 rfl
  rename_i hw
  rcases h4 : tblPutW s1.mem NID i (r.headD 0) with _ | m₂
  · rw [liftE_none, applyNStrE.k_name_put.none]; exact RefE.of_cls0 Err.cls_oob
  rw [liftE_some]
  simp only [applyNStrE.k_name_put]
  obtain ⟨hget, hP⟩ := hD.names.read _ _ _ _ hok
  have hnone := hD.names.fresh _ _ _ _ hfr
  have hq0 := ModeOK.slice0 hmode hq
  obtain ⟨hok', hR₁, hres, hf⟩ := nstr_A m a hR _ _ _ o l hP hq s hk hq0 hI
  have hX : parseNameEntryD st i.toNat (.str pre.toNat s) =
      (internNNode (.str (decI (tblW m NID pre)) s) >>= fun h =>
        pure { st with names := st.names.insert i.toNat h }) := by
    simp [parseNameEntryD, StateD.name, hget, StateD.freshName, IdTable.bound_eq, hnone]
  obtain ⟨hrun, hPost⟩ := nameEntryFinish hD hmode i (r.headD 0) _ _ _ _ hX hok' hR₁ hres hf
    (by tapart) (by tapart) (by tapart) h4 (by simpa [UInt64.lt_iff_toNat_lt] using hw) (z := 0)
  refine ⟨_, _, hrun, { hPost with hit := fun h36 h37 => ?_ }⟩
  have hfp := tblPutW_frame (.inl rfl) h4
  have c36 : rdW (s1.mem.arr64 CTL) 36 = rdW (m.arr64 CTL) 36 := by
    rw [← hfp.ctl 36 (by decide), h36]
  have c37 : rdW (s1.mem.arr64 CTL) 37 = rdW (m.arr64 CTL) 37 := by
    rw [← hfp.ctl 37 (by decide), h37]
  have hns := hR.base.nstr
  simp only [NStrR, consR_iff, StoreR] at hns
  have hm1 := nsinternW_hit hI hns.1.1 c36 c37
  rw [hm1] at hI hfp
  obtain ⟨hok'', hR₁', -, -⟩ := nstr_A m a hR _ _ _ o l hP hq s hk hq0 hI
  exact ⟨nstr_twin_hit hR.base.nstr hR₁'.base.nstr hok'', hfp⟩

/-- **`apply_nnum(i, pre, x)` refines `parseNameEntryD st i (.num pre x)`, both outcomes**. -/
@[refines_part ConRon.Arena.Frontend.parseNameEntryD "num"]
theorem applyNNum_ref (i pre x : Word) :
    RefE (closedNV p _root_.L.Checker.nvFns = true) (applyNNumE p m i pre x)
      (parseNameEntryD st i.toNat (.num pre.toNat x.toNat)) a (EntryPost m) := by
  simp only [applyNNumE]
  rcases h1 : tblGetE m NID R_UNDEFINED_NAME_INDEX pre with e1 | q
  · rw [applyNNumE.k_name_get.none]
    intro _ hk
    obtain ⟨rfl, hg, -⟩ := hD.names.getE_rej m NID st.names h1 hk
    exact nameEntry_undef st a _ _ _ (.inr ⟨_, rfl⟩) hg
  obtain ⟨hok, rfl⟩ := tblGetE_ok h1
  simp only [applyNNumE.k_name_get]
  rcases h2 : tblFreshE m NID R_NAME_INDEX_IS i with e2 | z
  · rw [applyNNumE.k_name_fresh.none]
    intro _ hk
    obtain ⟨rfl, hb, -⟩ := hD.names.freshE_rej m NID st.names h2 hk
    exact nameEntry_rebound st a _ _ _ (.inr ⟨_, rfl⟩)
      (by rw [(hD.names.read m NID st.names pre hok).1]; rfl) hb
  have hfr := tblFreshE_ok h2
  simp only [applyNNumE.k_name_fresh]
  rcases h3 : nninternW m (tblW m NID pre) x with _ | ⟨w, m₁⟩
  · rw [liftE_none, applyNNumE.k_intern_nnum.none]; exact RefE.of_cls0 Err.cls_oob
  rw [liftE_some]
  simp only [applyNNumE.k_intern_nnum]
  split
  · exact RefE.of_cls0 rfl
  rename_i hw
  rcases h4 : tblPutW m₁ NID i w with _ | m₂
  · rw [liftE_none, applyNNumE.k_name_put.none]; exact RefE.of_cls0 Err.cls_oob
  rw [liftE_some]
  simp only [applyNNumE.k_name_put]
  obtain ⟨hget, hP⟩ := hD.names.read _ _ _ _ hok
  have hnone := hD.names.fresh _ _ _ _ hfr
  obtain ⟨hok', hR₁, hres, hf⟩ := nnum_A m a hR w m₁ _ x hP h3
  have hX : parseNameEntryD st i.toNat (.num pre.toNat x.toNat) =
      (internNNode (.num (decI (tblW m NID pre)) x.toNat) >>= fun h =>
        pure { st with names := st.names.insert i.toNat h }) := by
    simp [parseNameEntryD, StateD.name, hget, StateD.freshName, IdTable.bound_eq, hnone]
  obtain ⟨hrun, hPost⟩ := nameEntryFinish hD hmode i w _ _ _ _ hX hok' hR₁ hres hf
    (by tapart) (by tapart) (by tapart) h4 (by simpa [UInt64.lt_iff_toNat_lt] using hw) (z := 0)
  exact ⟨_, _, hrun, hPost⟩

omit hD hR hmode in
/-- `apply_level`'s ok end after its reads: the interning `o` (the twin's `x`), then the put. -/
theorem applyLevel_tail (i : Word) (r : LevelRec) (x : AM LIdx) (o : Option (Word × Mem))
    (hX : parseLevelEntryD st i.toNat r =
      (x >>= fun l => pure { st with levels := st.levels.insert i.toNat l }))
    (hA : ∀ w m₁, o = some (w, m₁) → AM.ok x a ∧ ArenaD m₁ (AM.st x a) ∧ AM.res x a = decI w ∧
      DK m m₁ ∧ StateDR m₁ st ∧ ModeOK m₁) :
    RefE (closedNV p _root_.L.Checker.nvFns = true) (applyLevelE.k_intern_succ p i (liftE o))
      (parseLevelEntryD st i.toNat r) a (EntryPost m) := by
  rcases o with _ | ⟨w, m₁⟩
  · exact RefE.of_cls0 Err.cls_oob
  obtain ⟨hok, hR₁, hres, hdk, hD₁, hmo₁⟩ := hA w m₁ rfl
  simp only [liftE_some, applyLevelE.k_intern_succ, applyLevelE.j1]
  split
  · exact RefE.of_cls0 rfl
  rename_i hw
  rcases h4 : tblPutW m₁ LID i w with _ | m₂
  · rw [liftE_none, applyLevelE.k_level_put.none]; exact RefE.of_cls0 Err.cls_oob
  rw [liftE_some]
  simp only [applyLevelE.k_level_put]
  obtain ⟨hrun, hPost⟩ := levelEntryFinish hD₁ hmo₁ (A := []) (C := []) i w r x m₁ m₂
    hX hok hR₁ hres (MemFrame.refl [] [] m₁) (by simp) (by simp) (by simp) h4
    (by simpa [UInt64.lt_iff_toNat_lt] using hw) (z := 0)
  exact ⟨_, _, hrun, { hPost with dk := hdk.trans hPost.dk }⟩

/-- **`apply_level(i, k, a, c)` refines `parseLevelEntryD st i (levelRecW k a c)`, both
outcomes** (`levelRecW 1 a c = .succ a`, `2`: `.max a c`, `3`: `.imax a c`, `4`: `.param a`; on
another `k` the L code aborts): a reject is the twin's level entry failing at its index test or at
its first read that misses. -/
@[refines ConRon.Arena.Frontend.parseLevelEntryD]
theorem applyLevel_ref (i k a' c : Word) :
    RefE (closedNV p _root_.L.Checker.nvFns = true) (applyLevelE p m i k a' c)
      (parseLevelEntryD st i.toNat (levelRecW k a' c)) a (EntryPost m) := by
  simp only [applyLevelE]
  rcases h1 : tblFreshE m LID R_LEVEL_INDEX_IS i with e1 | z
  · rw [applyLevelE.k_level_fresh.none]
    intro _ hk
    obtain ⟨rfl, hb, -⟩ := hD.levels.freshE_rej m LID st.levels h1 hk
    exact levelEntry_rebound st a _ _ hb
  have hfr := tblFreshE_ok h1
  have hI := hD.levels.fresh m LID st.levels i hfr
  simp only [applyLevelE.k_level_fresh]
  -- a read that misses, the twin's first
  have rd : ∀ (rj : Word) (b' : ArrId) (x : Word) (e : Err),
      (rj = R_UNDEFINED_LEVEL_INDEX ∧ b' = LID ∨ rj = R_UNDEFINED_NAME_INDEX ∧ b' = NID) →
      tblGetE m b' rj x = .error e → e.cls ≠ 0 →
      (e.cls = 1 ∧ (b' = LID → st.levels.get? x.toNat = none) ∧
        (b' = NID → st.names.get? x.toNat = none)) := by
    intro rj b' x e hb he hk
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨rfl, hg, -⟩ := hD.levels.getE_rej m LID st.levels he hk
      exact ⟨rfl, fun _ => hg, fun h => absurd h (by decide)⟩
    · obtain ⟨rfl, hg, -⟩ := hD.names.getE_rej m NID st.names he hk
      exact ⟨rfl, fun h => absurd h (by decide), fun _ => hg⟩
  -- the interning's facts, per kind
  have fin : ∀ {A : List TieredArray} {C : List Word} (w : Word) (m₁ : Mem) (x : AM LIdx),
      AM.ok x a ∧ ArenaD m₁ (AM.st x a) ∧ AM.res x a = decI w ∧ MemFrame A C m m₁ →
      (DECL : TieredArray) ∉ A → (DLP : TieredArray) ∉ A → (NID : TieredArray) ∉ A →
      (LID : TieredArray) ∉ A → (EID : TieredArray) ∉ A → (∀ x ∈ A, x ∉ idArrs) →
      (∀ x ∈ C, x ∉ idCtl) → (0 : Word) ∉ C → (1 : Word) ∉ C →
      AM.ok x a ∧ ArenaD m₁ (AM.st x a) ∧ AM.res x a = decI w ∧ DK m m₁ ∧ StateDR m₁ st ∧
        ModeOK m₁ :=
    fun w m₁ x ⟨h1, h2, h3, hf⟩ hd hq hn hl he hs hc h0 h1' =>
      ⟨h1, h2, h3, DK.ofFrame hf hd hq, hD.frame hf hn hl he hd hq hs hc,
        MemFrame.modeOK hf h0 h1' hmode⟩
  by_cases k1 : k = 1
  · simp only [k1, ↓reduceIte]
    rcases h2 : tblGetE m LID R_UNDEFINED_LEVEL_INDEX a' with e2 | u
    · rw [applyLevelE.k_level_get.none]
      intro _ hk
      obtain ⟨hc, hg, -⟩ := rd _ _ _ _ (.inl ⟨rfl, rfl⟩) h2 hk
      rw [hc]
      exact levelEntry_read st a _ _ hI (.inl ⟨_, by simp [levelRecW], hg rfl⟩)
    obtain ⟨ha, rfl⟩ := tblGetE_ok h2
    obtain ⟨hga, hPa⟩ := hD.levels.read _ _ _ _ ha
    simp only [applyLevelE.k_level_get]
    refine applyLevel_tail p a i _ (internLNode (.succ (decI (tblW m LID a')))) _ ((by
      simp [parseLevelEntryD, levelRecW, StateD.level, hga, StateD.freshLevel,
        IdTable.bound_eq, hI])) fun w m₁ hI' => ?_
    exact fin w m₁ _ (succ_A m a hR w m₁ _ hPa hI') (by tapart) (by tapart) (by tapart)
      (by tapart) (by tapart) (by tctl) (by tctl) (by t01) (by t01)
  by_cases k2 : k = 2
  · simp only [k2, ↓reduceIte]
    rcases h2 : tblGetE m LID R_UNDEFINED_LEVEL_INDEX a' with e2 | u
    · rw [applyLevelE.k_level_get_2.none]
      intro _ hk
      obtain ⟨hc, hg, -⟩ := rd _ _ _ _ (.inl ⟨rfl, rfl⟩) h2 hk
      rw [hc]
      exact levelEntry_read st a _ _ hI
        (.inr (.inl ⟨a'.toNat, c.toNat, .inl (by simp [levelRecW]), .inl (hg rfl)⟩))
    obtain ⟨ha, rfl⟩ := tblGetE_ok h2
    obtain ⟨hga, hPa⟩ := hD.levels.read _ _ _ _ ha
    simp only [applyLevelE.k_level_get_2]
    rcases h3 : tblGetE m LID R_UNDEFINED_LEVEL_INDEX c with e3 | v
    · rw [applyLevelE.k_level_get_3.none]
      intro _ hk
      obtain ⟨hc, hg, -⟩ := rd _ _ _ _ (.inl ⟨rfl, rfl⟩) h3 hk
      rw [hc]
      exact levelEntry_read st a _ _ hI (.inr (.inl ⟨a'.toNat, c.toNat,
        .inl (by simp [levelRecW]), .inr ⟨by rw [hga]; rfl, hg rfl⟩⟩))
    obtain ⟨hc', rfl⟩ := tblGetE_ok h3
    obtain ⟨hgc, hPc⟩ := hD.levels.read _ _ _ _ hc'
    simp only [applyLevelE.k_level_get_3]
    refine applyLevel_tail p a i _ (internLNode (.max (decI (tblW m LID a')) (decI (tblW m LID c)))) _ ((by
      simp [parseLevelEntryD, levelRecW, StateD.level, hga, hgc, StateD.freshLevel,
        IdTable.bound_eq, hI])) fun w m₁ hI' => ?_
    exact fin w m₁ _ (max_A m a hR w m₁ _ _ hPa hPc hI') (by tapart) (by tapart) (by tapart)
      (by tapart) (by tapart) (by tctl) (by tctl) (by t01) (by t01)
  by_cases k3 : k = 3
  · simp only [k3, ↓reduceIte]
    rcases h2 : tblGetE m LID R_UNDEFINED_LEVEL_INDEX a' with e2 | u
    · rw [applyLevelE.k_level_get_4.none]
      intro _ hk
      obtain ⟨hc, hg, -⟩ := rd _ _ _ _ (.inl ⟨rfl, rfl⟩) h2 hk
      rw [hc]
      exact levelEntry_read st a _ _ hI
        (.inr (.inl ⟨a'.toNat, c.toNat, .inr (by simp [levelRecW]), .inl (hg rfl)⟩))
    obtain ⟨ha, rfl⟩ := tblGetE_ok h2
    obtain ⟨hga, hPa⟩ := hD.levels.read _ _ _ _ ha
    simp only [applyLevelE.k_level_get_4]
    rcases h3 : tblGetE m LID R_UNDEFINED_LEVEL_INDEX c with e3 | v
    · rw [applyLevelE.k_level_get_5.none]
      intro _ hk
      obtain ⟨hc, hg, -⟩ := rd _ _ _ _ (.inl ⟨rfl, rfl⟩) h3 hk
      rw [hc]
      exact levelEntry_read st a _ _ hI (.inr (.inl ⟨a'.toNat, c.toNat,
        .inr (by simp [levelRecW]), .inr ⟨by rw [hga]; rfl, hg rfl⟩⟩))
    obtain ⟨hc', rfl⟩ := tblGetE_ok h3
    obtain ⟨hgc, hPc⟩ := hD.levels.read _ _ _ _ hc'
    simp only [applyLevelE.k_level_get_5]
    refine applyLevel_tail p a i _ (internLNode (.imax (decI (tblW m LID a')) (decI (tblW m LID c)))) _ ((by
      simp [parseLevelEntryD, levelRecW, StateD.level, hga, hgc, StateD.freshLevel,
        IdTable.bound_eq, hI])) fun w m₁ hI' => ?_
    exact fin w m₁ _ (imax_A m a hR w m₁ _ _ hPa hPc hI') (by tapart) (by tapart) (by tapart)
      (by tapart) (by tapart) (by tctl) (by tctl) (by t01) (by t01)
  by_cases k4 : k = 4
  · simp only [k4, ↓reduceIte]
    rcases h2 : tblGetE m NID R_UNDEFINED_NAME_INDEX a' with e2 | u
    · rw [applyLevelE.k_name_get.none]
      intro _ hk
      obtain ⟨hc, -, hg⟩ := rd _ _ _ _ (.inr ⟨rfl, rfl⟩) h2 hk
      rw [hc]
      exact levelEntry_read st a _ _ hI (.inr (.inr ⟨_, by simp [levelRecW], hg rfl⟩))
    obtain ⟨ha, rfl⟩ := tblGetE_ok h2
    obtain ⟨hga, hPa⟩ := hD.names.read _ _ _ _ ha
    simp only [applyLevelE.k_name_get]
    refine applyLevel_tail p a i _ (internLNode (.param (decI (tblW m NID a')))) _ ((by
      simp [parseLevelEntryD, levelRecW, StateD.name, hga, StateD.freshLevel,
        IdTable.bound_eq, hI])) fun w m₁ hI' => ?_
    exact fin w m₁ _ (param_A m a hR w m₁ _ hPa hI') (by tapart) (by tapart) (by tapart)
      (by tapart) (by tapart) (by tctl) (by tctl) (by t01) (by t01)
  · simp only [k1, k2, k3, k4, ↓reduceIte]
    exact RefE.of_cls0 rfl

/-- **`apply_str(idx, a, c, d)` refines the `str` name entry of the string `S` the body `[c, d)`
holds, both outcomes**: the body unescaped into the pool (it only grows), `apply_nstr` on its slice,
and on a hit the slice dropped again (the top back), the twin's arena state then unchanged. -/
theorem applyStr_ref (hL : FrontLookups p) (hS : ScanLookups p) (b : ByteArray) (h64 : System.Platform.numBits = 64)
    (hsize : b.size < 2 ^ 63) (hm : m.arr8 IN = b.data) (idx a' c d : Word) (S : String)
    (hStr : c ≠ 0 → StrR b c d S) :
    RefE (closedNV p _root_.L.Checker.nvFns = true) (applyStrE p n m idx a' c d)
      (parseNameEntryD st idx.toNat (.str a'.toNat S)) a (EntryPost m) := by
  cases n with
  | zero => exact RefE.of_cls0 Err.cls_outOfFuel
  | succ n =>
  simp only [applyStrE]
  split
  · exact RefE.of_cls0 rfl
  rename_i hc0
  rcases h1 : callW p n "str_put_esc" [c, d] m with _ | ⟨r, m₁⟩
  · rw [liftE_none, applyStrE.k_str_put_esc.none]; exact RefE.of_cls0 Err.cls_oob
  rw [liftE_some]
  obtain ⟨s1, rfl, -, htop, hW⟩ := triple_of_callW (L.Front.Unescape.strPutEsc_specW p b.data
    (hS.get "byte_in") (hS.get "hex_val") (hS.get "hex4") (hS.get "esc_sur") (hS.get "esc_one")
    (hS.get "utf8_put") (hS.get "str_put_esc") n ⟨m, Locals.init []⟩ hm c d) h1
  obtain ⟨hg, hq, hk⟩ := ConAgua.Front.UnescapeLink.strPutEsc_link h64 b hsize m s1.mem hR.base.lit.1
    c d S (hStr hc0) _ hW
  have hD₁ := hD.frame (grows_frame _ _ hg) (by tapart) (by tapart)
  have hR₁ := L.Arena.ArenaD.grow _ _ hg _ hR
  have hmo₁ := L.Arena.ModeOK.grows hmode hg
  simp only [applyStrE.k_str_put_esc]
  split
  · exact RefE.of_cls0 rfl
  split
  · exact RefE.of_cls0 rfl
  have hN := applyNStr_ref p n hD₁ a hR₁ hmo₁ hL idx a' (r.headD 0) (r.tail.headD 0) S
    (by rw [htop]; exact hq) (by rw [htop]; exact hk)
  rcases h2 : applyNStrE p n s1.mem idx a' (r.headD 0) (r.tail.headD 0) with e2 | ⟨z, m₂⟩
  · rw [h2] at hN; rw [applyStrE.k_apply_nstr.none]; exact hN
  rw [h2] at hN
  obtain ⟨y, a₂, hrun, hP⟩ := hN
  have hdk := strPutEscW_dk hW
  simp only [applyStrE.k_apply_nstr]
  split
  · -- the node existed: the twin's state is `a`, the top back at `m.top`
    rename_i hc
    obtain ⟨rfl, hf⟩ := hP.hit hc.1 hc.2
    have hgQ := grows_drop hR.base.lit.1 hg
    have hfQ := hf.set0 m.top
    rw [htop]
    have hgQ' := L.Arena.ArenaD.grow _ _ hgQ _ hR
    refine ⟨y, a₂, hrun, ⟨⟨ArenaR.frame_ext _ _ (by simp [spArr, NID, NIDS]) (by simp [szC, spS, NID]) _ _
        hfQ a₂ hgQ'.base, DerR.frameT hfQ (by simp [spArr, NID, NIDS]) hgQ'.der⟩,
      hP.state.frame (MemFrame.setCtl m₂ 0 m.top) (by tapart) (by tapart),
      MemFrame.modeOK hfQ (h := L.Arena.ModeOK.grows hmode hgQ),
      (hdk.trans hP.dk).trans (DK.set64 _ _ (by decide) (by decide) _ _)⟩⟩
  · exact ⟨y, a₂, hrun, ⟨hP.arena, hP.state, hP.mode, hdk.trans hP.dk⟩⟩

end refs

/-! ## A name, level or header line -/

section rec
variable (p : Prog) {m : Mem} {st : StateD} {a : AState}

/-- A name step, as the record's. -/
theorem recName_ref {I : Nat} {nr : NameRec} {x : Except Err (Word × Mem)}
    (h : RefE (closedNV p _root_.L.Checker.nvFns = true) x (parseNameEntryD st I nr) a (EntryPost m)) :
    RefE (closedNV p _root_.L.Checker.nvFns = true) (applyRecE.k_apply_str p x)
      (applyRecord st (.name I nr)) a (RecPost m) :=
  RefE.tailMap_pure (f := fun v => (0, v.2)) (g := Sum.inl) (fun _ => rfl) (fun ⟨_, _⟩ => rfl) id
    (fun _ _ _ hP => ⟨hP.arena, hP.state, hP.mode, hP.dk⟩) h

/-- A level step, as the record's. -/
theorem recLevel_ref {I : Nat} {lr : LevelRec} {x : Except Err (Word × Mem)}
    (h : RefE (closedNV p _root_.L.Checker.nvFns = true) x (parseLevelEntryD st I lr) a (EntryPost m)) :
    RefE (closedNV p _root_.L.Checker.nvFns = true) (applyRecE.k_apply_str p x)
      (applyRecord st (.level I lr)) a (RecPost m) :=
  RefE.tailMap_pure (f := fun v => (0, v.2)) (g := Sum.inl) (fun _ => rfl) (fun ⟨_, _⟩ => rfl) id
    (fun _ _ _ hP => ⟨hP.arena, hP.state, hP.mode, hP.dk⟩) h

/-- **`apply_rec(pl, idx, a, c, d)` refines con-ron's `applyRecord` on a name, level or header
line, both outcomes**: on fields `f` that con-leche's scanner relates to the record `r` (`RecR`), an
ok run ends as `RecPost`, a reject is the twin's `applyRecord` failing on `r`. -/
theorem applyRec_ref (hL : FrontLookups p) (n : Nat) (hD : StateDR m st) (hR : ArenaD m a)
    (hmode : ModeOK m) (hS : ScanLookups p) (b : ByteArray) (h64 : System.Platform.numBits = 64)
    (hsize : b.size < 2 ^ 63) (hm : m.arr8 IN = b.data) (f : Fld) (r : LineRec)
    (hRec : f.pl ≠ 0 → RecR b r f) :
    RefE (closedNV p _root_.L.Checker.nvFns = true) (applyRecE p n m f.pl f.idx f.a f.c f.d)
      (applyRecord st r) a (RecPost m) := by
  cases n with
  | zero => exact RefE.of_cls0 Err.cls_outOfFuel
  | succ n =>
  simp only [applyRecE]
  split
  · exact RefE.of_cls0 rfl
  rename_i hpl0
  have hRR := hRec hpl0
  split
  · -- the header
    have hr : r = .header := by
      rcases r with ⟨_, _ | _⟩ | ⟨_, _ | _ | _ | _⟩ | _ | _ | _ <;> simp_all [RecR, PlR, NameR]
    subst hr
    exact ⟨_, _, rfl, ⟨hR, hD, hmode, DK.refl m⟩⟩
  split
  · exact RefE.of_cls0 (by decide)
  rename_i hpl7 hnone
  simp only [not_or] at hnone
  obtain ⟨hidx, ha⟩ := hnone
  split
  · -- a `str` name
    rename_i hpl1
    rcases r with ⟨I, (⟨P, S⟩ | ⟨P, N⟩)⟩ | ⟨_, (_ | ⟨_, _⟩ | ⟨_, _⟩ | _)⟩ | _ | _ | _ | _ <;>
      simp only [RecR, PlR, NameR] at hRR
    · obtain ⟨hI, -, hP, hStr⟩ := hRR
      have h := applyStr_ref p n hD a hR hmode hL hS b h64 hsize hm f.idx f.a f.c f.d S hStr
      rw [hI hidx, hP ha] at h
      exact recName_ref p h
    all_goals simp_all
  rename_i hpl1
  split
  · exact RefE.of_cls0 (by decide)
  rename_i hcn
  split
  · -- a `num` name
    rename_i hpl2
    have hc : f.c ≠ NONE := fun h' => hcn ⟨h', .inl hpl2⟩
    rcases r with ⟨I, (⟨P, S⟩ | ⟨P, N⟩)⟩ | ⟨_, (_ | ⟨_, _⟩ | ⟨_, _⟩ | _)⟩ | _ | _ | _ | _ <;>
      simp only [RecR, PlR, NameR] at hRR
    · exact absurd (hRR.2.1.symm.trans hpl2) (by decide)
    · obtain ⟨hI, -, hP, hN⟩ := hRR
      have h := applyNNum_ref p hD a hR hmode f.idx f.a f.c
      rw [hI hidx, hP ha, hN hc] at h
      exact recName_ref p h
    all_goals simp_all
  · -- a level
    rename_i hpl2
    have h := applyLevel_ref p hD a hR hmode f.idx (f.pl - 2) f.a f.c
    rcases r with ⟨_, (⟨_, _⟩ | ⟨_, _⟩)⟩ | ⟨I, (U | ⟨U, V⟩ | ⟨U, V⟩ | U)⟩ | _ | _ | _ | _ <;>
      simp only [RecR, PlR, NameR] at hRR
    · simp_all
    · simp_all
    · obtain ⟨hI, hp, hU⟩ := hRR
      have hk : levelRecW (f.pl - 2) f.a f.c = .succ U := by
        rw [hp]; show LevelRec.succ f.a.toNat = _; rw [hU ha]
      rw [hk, hI hidx] at h
      exact recLevel_ref p h
    · obtain ⟨hI, hp, hU, hV⟩ := hRR
      have hc : f.c ≠ NONE := fun h' => hcn ⟨h', .inr (.inl hp)⟩
      have hk : levelRecW (f.pl - 2) f.a f.c = .max U V := by
        rw [hp]; show LevelRec.max f.a.toNat f.c.toNat = _; rw [hU ha, hV hc]
      rw [hk, hI hidx] at h
      exact recLevel_ref p h
    · obtain ⟨hI, hp, hU, hV⟩ := hRR
      have hc : f.c ≠ NONE := fun h' => hcn ⟨h', .inr (.inr hp)⟩
      have hk : levelRecW (f.pl - 2) f.a f.c = .imax U V := by
        rw [hp]; show LevelRec.imax f.a.toNat f.c.toNat = _; rw [hU ha, hV hc]
      rw [hk, hI hidx] at h
      exact recLevel_ref p h
    · obtain ⟨hI, hp, hU⟩ := hRR
      have hk : levelRecW (f.pl - 2) f.a f.c = .param U := by
        rw [hp]; show LevelRec.param f.a.toNat = _; rw [hU ha]
      rw [hk, hI hidx] at h
      exact recLevel_ref p h
    all_goals simp_all

end rec

end L.Front
