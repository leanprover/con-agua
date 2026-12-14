module

public import ConAgua.Verdict.FrontE
public import ConAgua.Front.IndApplyRefine3
import ConAgua.Checker.NoVerdictTree
import all ConAgua.Front.IndApplyRefine3
import ConAgua.L.ModelGen
public import ConAgua.Checker.NoVerdictFns
import all ConAgua.Front.IndApply
import ConAgua.L.WordOff

@[expose] public section

/-!
# `validateIndD`'s leaf checks: one model and one refinement each (lane `unify-kit`, helper `vi`)

`vi_unsafe`, `vi_np_go`, `vi_ctor` and `vi_rec_idx` have unified models (`l_model … unified`;
`vi_ctor`'s and `vi_rec_idx`'s callees outside the verdict closure lifted, `nv`). Their ok halves
are facts about the records (no type is unsafe, the `numParams` agree, the twin's constructor
checks pass, the recursor's indices agree), not twin runs, so each refinement is a `RefC`
(`Arena/Verdict.lean`): `unsafe_ref` (its claim `validateIndD`'s record verdict), `npGo_ref`,
`ctor_ref` (`CtorPost`/`CtorErr`: `CtorOK`/`CtorFail`), `recIdx_ref` (`RecIdxPost`/`RecIdxFail`).
The callers' word models read these functions through their runs (`callW`); their ok refinements
take the ok half by `RefC.run_okW`, their error claims the error half by `RefC.run_err`.
-/

open Std.WP
open scoped Lean.Order
open L.Arena
open ConRon.Arena
open ConRon.Arena.Frontend
open ConLeche.Frontend (IndCtorRec IndTypeRec IndRecRec)

set_option experimental.vcgen true

namespace L.Front.Ind
open L.Front

/-! ## The models -/

l_model viUnsafe_specE (p : Prog) (hf : p.lookup "vi_unsafe" = some viUnsafe)
  fns [hf ↦ viUnsafeE] grind [arena_grind] extra [L.Arena.ld64_rdW_specE] unified

l_model viFlagsGo_specE (p : Prog) (hf : p.lookup "vi_flags_go" = some viFlagsGo)
  fns [hf ↦ viFlagsGoE] grind [arena_grind] extra [L.Arena.ld64_rdW_specE] unified

l_model viNpGo_specE (p : Prog) (hf : p.lookup "vi_np_go" = some viNpGo)
  fns [hf ↦ viNpGoE] grind [arena_grind] extra [L.Arena.ld64_rdW_specE] unified

l_model viCtor_specE (p : Prog) (hL : IndApplyLookups p)
  fns [hL.vi_ctor ↦ viCtorE]
  specs [findLast_spec p hL n, nameGet_specE p hL.decl.expr.front n, exprGet_specE p hL.decl.expr n,
    tele_spec p hL n]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

l_model recIdx_specE (p : Prog) (hL : IndApplyLookups p)
  fns [hL.vi_rec_idx ↦ recIdxE]
  specs [sortTele_spec p hL.pi_sort_tele_len hL.e_view n]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

l_model viAllGo_specE (p : Prog) (hL : IndApplyLookups p)
  fns [hL.vi_all_go ↦ viAllGoE]
  specs [iflAlloc_spec p hL.ifl_alloc n, viIdsGo_specE p hL n, iflEq_spec p hL n,
    nameGet_specE p hL.decl.expr.front n]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-! ## `vi_unsafe` -/

/-- **`vi_unsafe`'s ok half**: the memory unchanged, no type record from `j` on is unsafe. -/
structure UnsafePost (m : Mem) (tys : List IndTypeRec) (j : Word) (v : Word × Mem) : Prop where
  mem : v.2 = m
  safe : ∀ k (hk : k < tys.length), j.toNat ≤ k → tys[k].isUnsafe = false

/-- **`vi_unsafe`, both outcomes**: its decline is `validateIndD`'s first check
(`tys.any isUnsafe`, a record verdict). -/
theorem unsafe_ref {b : ByteArray} {m : Mem} {tys : List IndTypeRec} {to tn : Word}
    (hL : ListF (TyF b m) m 13 to.toNat tys) (htn : tn.toNat = tys.length)
    (hto : to.toNat + 13 * tys.length < 2 ^ 63) (p : Prog) (st : StateD) (cts : List IndCtorRec)
    (rcs : List IndRecRec) (a : AState) :
    ∀ n j, RefC True (viUnsafeE p n m to tn j)
      (UnsafePost m tys j)
      (VerdictClaimL (ConRon.Arena.Frontend.validateIndD st tys cts rcs) a) := by
  intro n
  induction n with
  | zero => intro j; simp only [viUnsafeE, RefC_error]; exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n ih =>
    intro j
    by_cases hle : tn ≤ j
    · rw [viUnsafeE.arm1 p n m to tn j hle]
      exact ⟨rfl, fun k hk hjk => by have := UInt64.le_iff_toNat_le.mp hle; omega⟩
    have hj := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hle)
    have hj1 := L.toNat_add_one_of_word_lt j tn (UInt64.not_le.mp hle)
    have hix : (to + 13 * j + 7).toNat = to.toNat + 13 * j.toNat + 7 := widx _ _ _ _ (by simp; omega)
    obtain ⟨-, -, -, h7, -, -⟩ := hL.2.2 j.toNat (by omega)
    by_cases h0 : rdW (m.arr64 IFR) (to + 13 * j + 7) = 0
    · rw [viUnsafeE.arm2 p n m to tn j hle h0]
      have ih1 := ih (j + 1)
      rcases h1 : viUnsafeE p n m to tn (j + 1) with e | ⟨u, m₁⟩ <;> rw [h1] at ih1
      · rw [viUnsafeE.k_vi_unsafe.none]; exact ih1
      obtain ⟨rfl, ih2⟩ := ih1
      rw [viUnsafeE.k_vi_unsafe.arm1]
      refine ⟨rfl, fun k hk hjk => ?_⟩
      by_cases hkj : k = j.toNat
      · subst hkj
        rw [wd_eq, hix] at h0
        rw [h0] at h7
        cases hu : tys[j.toNat].isUnsafe
        · rfl
        · rw [hu] at h7; simp [BoolW] at h7
      · exact ih2 k hk (by rw [hj1]; omega)
    · rw [viUnsafeE.abort1 p n m to tn j hle h0]
      intro _ _
      have hu : tys[j.toNat].isUnsafe = true := by
        rw [wd_eq, hix] at h0
        cases hu : tys[j.toNat].isUnsafe
        · rw [hu] at h7; simp [BoolW] at h7; exact absurd h7 h0
        · rfl
      have hany : tys.any (·.isUnsafe) = true := List.any_eq_true.mpr ⟨_, List.getElem_mem _, hu⟩
      refine .inr ⟨.declined "unsafe inductive declaration", a, ?_, ?_⟩
      · show (ConRon.Arena.Frontend.validateIndD st tys cts rcs).run a = _
        simp [ConRon.Arena.Frontend.validateIndD, hany]
        rfl
      · simp [RecordVerdict.toError, Err.cls, R_UNSAFE_INDUCTIVE_DECLARATION]


/-! ## `vi_flags_go` -/

/-- A type record's `flags` word against con-leche's feature flags: some but not all present
(`indTypeRecFlagsPartial`), all present (`indTypeRecFlags` is `some`). -/
theorem tyRecFlagsW_31 (t : IndTypeRec) :
    ((tyRecFlagsW t &&& 31 ≠ 0 ∧ tyRecFlagsW t &&& 31 ≠ 31) ↔ indTypeRecFlagsPartial t = true) ∧
      (tyRecFlagsW t &&& 31 = 31 ↔ (indTypeRecFlags t).isSome = true) := by
  obtain ⟨_, _, _, _, _, _, _, _, fI, fK, fP, fE, fL⟩ := t
  simp only [tyRecFlagsW, indTypeRecFlagsPartial, indTypeRecFlags]
  rcases fI with _ | _ | _ <;> rcases fK with _ | _ | _ <;> rcases fP with _ | _ | _ <;>
    rcases fE with _ | _ | _ <;> rcases fL with _ | _ | _ <;> decide

/-- **The block's feature flags are malformed** (`blockFlagsErrD`): `validateIndD`'s verdict is
`invalid`. -/
theorem validateIndD_flags {st : StateD} {a : AState} {tys : List IndTypeRec} {cts : List IndCtorRec}
    {rcs : List IndRecRec} (hsafe : (tys.any fun x => x.isUnsafe) = false)
    (hfl : (blockFlagsErrD tys).isSome) :
    ∃ v, (ConRon.Arena.Frontend.validateIndD st tys cts rcs).run a = .ok (.inl v, a) ∧
      twinCls v.toError = 1 := by
  obtain ⟨msg, hm⟩ := Option.isSome_iff_exists.mp hfl
  refine ⟨.invalid msg, ?_, by simp [RecordVerdict.toError, twinCls]⟩
  unfold ConRon.Arena.Frontend.validateIndD
  simp only [hsafe, hm, Bool.false_eq_true, ite_false]
  rfl

/-- The type records that carry the feature flags. -/
abbrev flagged (tys : List IndTypeRec) : List IndTypeRec := tys.filter fun t => (indTypeRecFlags t).isSome

/-- **`blockFlagsErrD`, when no type record is partial**: nothing wrong exactly when none or all
of the type records carry the feature flags. -/
theorem blockFlagsErrD_isNone {tys : List IndTypeRec}
    (hp : ∀ k (hk : k < tys.length), indTypeRecFlagsPartial tys[k] = false) :
    (blockFlagsErrD tys).isNone = ((flagged tys).length = 0 ∨ (flagged tys).length = tys.length) := by
  have h1 : tys.any indTypeRecFlagsPartial = false := List.any_eq_false.mpr (fun t ht => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht; simp [hp k hk])
  have hA : (tys.all fun t => (indTypeRecFlags t).isSome) = true ↔ (flagged tys).length = tys.length := by
    rw [List.all_eq_true, List.length_filter_eq_length_iff]
  have hN : (tys.all fun t => (indTypeRecFlags t).isNone) = true ↔ (flagged tys).length = 0 := by
    rw [List.all_eq_true, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    simp [Option.isNone_iff_eq_none]
  unfold blockFlagsErrD
  rw [ite_eq_right (by simp [h1])]
  by_cases hc : ((tys.all fun t => (indTypeRecFlags t).isSome) ||
      (tys.all fun t => (indTypeRecFlags t).isNone)) = true
  · rw [ite_eq_left hc]
    simp only [Bool.or_eq_true] at hc
    apply propext; simp only [Option.isNone_none, true_iff]
    rcases hc with hc | hc
    · exact .inr (hA.mp hc)
    · exact .inl (hN.mp hc)
  · rw [ite_eq_right hc]
    simp only [Bool.or_eq_true, not_or] at hc
    apply propext; simp only [Option.isNone_some, Bool.false_eq_true, false_iff, not_or]
    exact ⟨fun h => hc.2 (hN.mpr h), fun h => hc.1 (hA.mpr h)⟩

/-- **`vi_flags_go`'s ok half**: the memory unchanged, no type record from `j` on carries some
but not all of the feature flags, and the count of those from `j` on that carry them. -/
structure FlagsPost (m : Mem) (tys : List IndTypeRec) (j : Word) (v : Word × Mem) : Prop where
  mem : v.2 = m
  nopart : ∀ k (hk : k < tys.length), j.toNat ≤ k → indTypeRecFlagsPartial tys[k] = false
  cnt : v.1.toNat = (flagged (tys.drop j.toNat)).length

/-- **`vi_flags_go`, both outcomes**: its reject is `validateIndD`'s second check
(`blockFlagsErrD`'s first: a type record with some but not all of the feature flags). -/
theorem flags_ref {b : ByteArray} {m : Mem} {tys : List IndTypeRec} {to tn : Word}
    (hL : ListF (TyF b m) m 13 to.toNat tys) (htn : tn.toNat = tys.length)
    (hto : to.toNat + 13 * tys.length < 2 ^ 63) (p : Prog) (st : StateD) (cts : List IndCtorRec)
    (rcs : List IndRecRec) (a : AState) (hsafe : (tys.any fun x => x.isUnsafe) = false) :
    ∀ n j, RefC True (viFlagsGoE p n m to tn j)
      (FlagsPost m tys j)
      (VerdictClaimL (ConRon.Arena.Frontend.validateIndD st tys cts rcs) a) := by
  intro n
  induction n with
  | zero => intro j; simp only [viFlagsGoE, RefC_error]; exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n ih =>
    intro j
    by_cases hle : tn ≤ j
    · rw [viFlagsGoE.arm1 p n m to tn j hle]
      have hj := UInt64.le_iff_toNat_le.mp hle
      refine ⟨rfl, fun k hk hjk => by omega, ?_⟩
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
    have hj := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hle)
    have hj1 := L.toNat_add_one_of_word_lt j tn (UInt64.not_le.mp hle)
    have hix : (to + 13 * j + 6).toNat = to.toNat + 13 * j.toNat + 6 := widx _ _ _ _ (by simp; omega)
    have h9 := (hL.2.2 j.toNat (by omega)).2.2.2.2.2.2.2.2
    have hw : rdW (m.arr64 IFR) (to + 13 * j + 6) = tyRecFlagsW tys[j.toNat] := by
      rw [← h9, wd_eq, hix]
    obtain ⟨hP, hS⟩ := tyRecFlagsW_31 tys[j.toNat]
    by_cases hp : rdW (m.arr64 IFR) (to + 13 * j + 6) &&& 31 ≠ 0 ∧
        rdW (m.arr64 IFR) (to + 13 * j + 6) &&& 31 ≠ 31
    · rw [viFlagsGoE.abort1 p n m to tn j hle hp]
      intro _ _
      rw [hw] at hp
      have hfl : (blockFlagsErrD tys).isSome := by
        unfold blockFlagsErrD
        rw [ite_eq_left (List.any_eq_true.mpr ⟨_, List.getElem_mem _, hP.mp hp⟩)]; rfl
      obtain ⟨v, hv, hcl⟩ := validateIndD_flags (st := st) (a := a) (cts := cts) (rcs := rcs) hsafe hfl
      exact .inr ⟨v, a, hv, by rw [hcl]; decide⟩
    rw [viFlagsGoE.arm2 p n m to tn j hle hp]
    have ih1 := ih (j + 1)
    rcases h1 : viFlagsGoE p n m to tn (j + 1) with e | ⟨c, m₁⟩ <;> rw [h1] at ih1
    · rw [viFlagsGoE.k_vi_flags_go.none]; exact ih1
    obtain ⟨hm1, ih2, ih3⟩ := ih1
    rw [hj1] at ih2 ih3
    have hnp : indTypeRecFlagsPartial tys[j.toNat] = false := by
      rw [hw] at hp
      cases h : indTypeRecFlagsPartial tys[j.toNat]
      · rfl
      · exact absurd (hP.mpr h) hp
    have hpost : ∀ k (hk : k < tys.length), j.toNat ≤ k → indTypeRecFlagsPartial tys[k] = false :=
      fun k hk hjk => by
        by_cases hkj : k = j.toNat
        · subst hkj; exact hnp
        · exact ih2 k hk (by omega)
    have hd := List.drop_eq_getElem_cons (l := tys) (i := j.toNat) (by omega)
    have hb : (flagged (tys.drop (j.toNat + 1))).length ≤ tys.length :=
      Nat.le_trans (List.length_filter_le _ _) (by simp)
    by_cases h31 : rdW (m.arr64 IFR) (to + 13 * j + 6) &&& 31 = 31
    · rw [viFlagsGoE.k_vi_flags_go.arm1 _ _ _ _ h31]
      rw [hw] at h31
      refine ⟨hm1, hpost, ?_⟩
      rw [hd]
      simp only [flagged, List.filter_cons, hS.mp h31, ite_true, List.length_cons] at ih3 hb ⊢
      rw [L.toNat_add_of_lt c 1 (by simp; omega), ih3]; rfl
    · rw [viFlagsGoE.k_vi_flags_go.arm2 _ _ _ _ h31]
      rw [hw] at h31
      have hn : (indTypeRecFlags tys[j.toNat]).isSome = false := by
        cases h : (indTypeRecFlags tys[j.toNat]).isSome
        · rfl
        · exact absurd (hS.mpr h) h31
      refine ⟨hm1, hpost, ?_⟩
      rw [hd]
      simp only [flagged, List.filter_cons, hn, Bool.false_eq_true, ite_false]
      exact ih3

/-! ## `vi_np_go` -/

/-- **`vi_np_go`'s ok half**: the memory unchanged, every type record from `j` on has
`numParams = d`. -/
structure NpGoPost (m : Mem) (tys : List IndTypeRec) (d j : Word) (v : Word × Mem) : Prop where
  mem : v.2 = m
  np : ∀ k (hk : k < tys.length), j.toNat ≤ k → tys[k].numParams = d.toNat

/-- **`vi_np_go`'s error half**: an error of class `≠ 0` (the decline) means some type record from
`j` on has `numParams ≠ d`. -/
def NpGoFail (tys : List IndTypeRec) (d j : Word) (e : Err) : Prop :=
  e.cls ≠ 0 → e = .abort R_INDUCTIVE_BLOCK_WHOSE ∧
    ∃ k, ∃ hk : k < tys.length, j.toNat ≤ k ∧ tys[k].numParams ≠ d.toNat

/-- **`vi_np_go`, both outcomes.** -/
theorem npGo_ref {b : ByteArray} {m : Mem} {tys : List IndTypeRec} {to tn d : Word}
    (hL : ListF (TyF b m) m 13 to.toNat tys) (htn : tn.toNat = tys.length)
    (hto : to.toNat + 13 * tys.length < 2 ^ 63) (p : Prog) :
    ∀ n j, RefC True (viNpGoE p n m to tn d j)
      (NpGoPost m tys d j) (NpGoFail tys d j) := by
  intro n
  induction n with
  | zero => intro j; simp only [viNpGoE, RefC_error]; exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n ih =>
    intro j
    by_cases hle : tn ≤ j
    · rw [viNpGoE.arm1 p n m to tn d j hle]
      exact ⟨rfl, fun k hk hjk => by have := UInt64.le_iff_toNat_le.mp hle; omega⟩
    have hj := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hle)
    have hj1 := L.toNat_add_one_of_word_lt j tn (UInt64.not_le.mp hle)
    have hix : (to + 13 * j + 10).toNat = to.toNat + 13 * j.toNat + 10 := widx _ _ _ _ (by simp; omega)
    obtain ⟨-, -, -, -, -, h10, -⟩ := hL.2.2 j.toNat (by omega)
    by_cases h0 : rdW (m.arr64 IFR) (to + 13 * j + 10) = d
    · rw [viNpGoE.arm2 p n m to tn d j hle h0]
      have ih1 := ih (j + 1)
      rcases h1 : viNpGoE p n m to tn d (j + 1) with e | ⟨u, m₁⟩ <;> rw [h1] at ih1
      · rw [viNpGoE.k_vi_np_go.none]
        intro _ hk
        obtain ⟨he, k, hk', hjk, hne⟩ := ih1 trivial hk
        exact ⟨he, k, hk', by rw [hj1] at hjk; omega, hne⟩
      obtain ⟨rfl, ih2⟩ := ih1
      rw [viNpGoE.k_vi_np_go.arm1]
      refine ⟨rfl, fun k hk hjk => ?_⟩
      by_cases hkj : k = j.toNat
      · subst hkj
        rw [wd_eq, hix] at h0
        rw [← h10.1, h0]
      · exact ih2 k hk (by rw [hj1]; omega)
    · rw [viNpGoE.abort1 p n m to tn d j hle h0]
      intro _ _
      refine ⟨rfl, j.toNat, by omega, Nat.le_refl _, fun he => h0 ?_⟩
      rw [wd_eq, hix]
      apply UInt64.toNat_inj.mp
      rw [h10.1, he]

/-! ## `vi_ctor` -/

/-- The twin's `ctorIx` map of the constructor names `CN`. -/
def ctorIxOf (CN : List NIdx) : Std.HashMap NIdx Nat :=
  (CN.foldl (fun (mi : Std.HashMap NIdx Nat × Nat) x => (mi.1.insert x mi.2, mi.2 + 1)) (∅, 0)).1

/-- **The twin's checks of one constructor pass**: record `k` is the last one named `nn` among the
constructor names `CN`, and its `cidx`, `induct` and telescope agree. -/
def CtorOK (st : StateD) (a : AState) (cts : List IndCtorRec) (CN : List NIdx) (nn : NIdx)
    (j : Nat) (T : NIdx) (np fuel : Nat) (k : Nat) : Prop :=
  ∃ hk : k < cts.length,
    (CN.foldl (fun (mi : Std.HashMap NIdx Nat × Nat) x => (mi.1.insert x mi.2, mi.2 + 1)) (∅, 0)).1[nn]? =
      some k ∧
    (∀ ci, cts[k].cidx = some ci → ci = j) ∧
    (∀ iw, cts[k].induct = some iw → (st.name iw).run a = .ok (T, a)) ∧
    ∃ cty, (getDeclD st cts[k].cv.type).run a = .ok (cty, a) ∧
      (ConRon.Arena.Frontend.indPiTeleLen fuel cty).run a = .ok (np + cts[k].numFields, a)

/-- **The twin's checks of constructor `nn` (number `j` of the type named `T`) fail**: no record
of that name, or its `cidx`, its `induct`, or its telescope disagrees (each an `.invalid`
verdict), or its `induct` or its type does not read (an `.invalid` failure). -/
def CtorFail (st : StateD) (a : AState) (cts : List IndCtorRec) (CN : List NIdx) (nn : NIdx)
    (j : Nat) (T : NIdx) (np fuel : Nat) : Prop :=
  (ctorIxOf CN)[nn]? = none ∨
  ∃ k, (ctorIxOf CN)[nn]? = some k ∧ ∃ hk : k < cts.length,
    ((∃ ci, cts[k].cidx = some ci ∧ ci ≠ j) ∨
     ((∀ ci, cts[k].cidx = some ci → ci = j) ∧
      ((∃ iw iwn, cts[k].induct = some iw ∧ (st.name iw).run a = .ok (iwn, a) ∧ iwn ≠ T) ∨
       (∃ iw ce, cts[k].induct = some iw ∧ (st.name iw).run a = .error ce ∧ twinCls ce = 1) ∨
       ((∀ iw, cts[k].induct = some iw → (st.name iw).run a = .ok (T, a)) ∧
        ((∃ ce, (getDeclD st cts[k].cv.type).run a = .error ce ∧ twinCls ce = 1) ∨
         ∃ cty tele, (getDeclD st cts[k].cv.type).run a = .ok (cty, a) ∧
          (ConRon.Arena.Frontend.indPiTeleLen fuel cty).run a = .ok (tele, a) ∧
          np + cts[k].numFields ≠ tele)))))

/-- `ifl_find_last` found nothing: no word of the slice is `x`. -/
theorem findLastW_zero : ∀ (n : Nat) (m : Mem) (o x j f k : Word), findLastW n m o x j = some (f, k) →
    o.toNat + j.toNat < 2 ^ 64 → f = 0 → ∀ k', k' < j.toNat → wd m IFL (o.toNat + k') ≠ x := by
  intro n
  induction n with
  | zero => intro m o x j f k h; simp [findLastW] at h
  | succ n ih =>
    intro m o x j f k h hb hf
    simp only [findLastW] at h
    split at h
    · rename_i hj0; subst hj0; intro k' hk'; simp at hk'
    rename_i hj0
    have hj0' : j.toNat ≠ 0 := fun e => hj0 (UInt64.toNat_inj.mp (by simpa using e))
    have hj1 : (j - 1).toNat = j.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp
    have hoj : (o + j - 1).toNat = o.toNat + (j.toNat - 1) := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [L.toNat_add_of_lt _ _ hb]; simp; omega)),
        L.toNat_add_of_lt _ _ hb]; simp; omega
    split at h
    · cases h; exact absurd hf (by decide)
    · rename_i hx
      rw [wd_eq, hoj] at hx
      rcases hr : findLastW n m o x (j - 1) with _ | ⟨f', k''⟩ <;>
        simp only [hr, findLastW.k_ifl_find_last, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := ih m o x (j - 1) _ _ hr (by rw [hj1]; omega) hf
      rw [hj1] at this
      intro k' hk'
      by_cases hk : k' = j.toNat - 1
      · subst hk; exact hx
      · exact this k' (by omega)

/-- **`vi_ctor`'s ok half**: the memory unchanged, the record's pointer `co + 10 k`, and the twin's
checks of record `k` pass. -/
structure CtorPost (st : StateD) (a : AState) (cts : List IndCtorRec) (m : Mem)
    (nn j tt np fuel cno co : Word) (v : Word × Mem) : Prop where
  mem : v.2 = m
  ok : ∃ k, v.1 = co + 10 * UInt64.ofNat k ∧ CtorOK st a cts (islice m cno.toNat cts.length)
    (decI nn) j.toNat (decI tt) np.toNat fuel.toNat k

/-- **`vi_ctor`'s error half**: an error of class `≠ 0` is a reject (class `1`), and the twin's
checks of the constructor fail (with the type's name handle below `2^32`). -/
def CtorErr (st : StateD) (a : AState) (cts : List IndCtorRec) (m : Mem)
    (nn j tt np fuel cno : Word) (e : Err) : Prop :=
  HW tt → e.cls ≠ 0 → e.cls = 1 ∧
    CtorFail st a cts (islice m cno.toNat cts.length) (decI nn) j.toNat (decI tt) np.toNat fuel.toNat

/-- **`vi_ctor`, both outcomes**: against the twin's constructor lookup and checks. -/
theorem ctor_ref {b : ByteArray} {m : Mem} {a : AState} {st : StateD} (hR : ArenaR m a)
    (hD : StateDR m st) {cts : List IndCtorRec} {nn j tt np fuel cno cn co : Word}
    (hCt : ListF (CtF b m) m 10 co.toNat cts) (hcn : cn.toNat = cts.length)
    (hCN : ∀ k, k < cts.length → (wd m IFL (cno.toNat + k)).toNat < 2 ^ 32)
    (hcnb : cno.toNat + cts.length < 2 ^ 63) (hnn : HW nn) (hnp : np.toNat < 10 ^ 18)
    (hco : co.toNat + 10 * cts.length < 2 ^ 63) (p : Prog) (n : Nat) :
    RefC True (viCtorE p n m nn j tt np fuel cno cn co)
      (CtorPost st a cts m nn j tt np fuel cno co) (CtorErr st a cts m nn j tt np fuel cno) := by
  cases n with
  | zero => exact fun _ _ hk => absurd Err.cls_outOfFuel hk
  | succ n =>
  rw [viCtorE.arm1]
  rcases hf : findLastW n m cno nn cn with _ | ⟨f, k⟩
  · rw [liftE_none, viCtorE.k_ifl_find_last.none]; exact fun _ _ hk => absurd Err.cls_oob hk
  rw [liftE_some]
  by_cases hf0 : f = 0
  · rw [viCtorE.k_ifl_find_last.abort1 p n j tt np fuel co m f k hf0]
    refine fun _ _ _ => ⟨by decide, .inl ?_⟩
    unfold ctorIxOf
    rw [ctorIx_last.ctorIx_absent _ ∅ 0 (decI nn) fun k' hk' he => ?_]
    · simp
    rw [islice_length] at hk'
    rw [islice_get] at he
    exact findLastW_zero n m cno nn cn _ _ hf (by omega) hf0 k' (by omega) (decI_inj (hCN k' hk') hnn he)
  obtain ⟨f1, f2, f3⟩ := findLastW_facts n m cno nn cn f k hf (by omega) hf0
  rw [hcn] at f1 f3
  have hkk : (UInt64.ofNat k.toNat) = k := UInt64.ofNat_toNat
  obtain ⟨-, -, hct⟩ := hCt
  obtain ⟨⟨c1, -, c3⟩, c4, c5, c6, c7⟩ := hct k.toNat f1
  -- the record's words
  have hk10 : (10 : Word).toNat = 10 := rfl
  have ix : ∀ s : Word, s.toNat < 10 → (co + 10 * k + s).toNat = co.toNat + 10 * k.toNat + s.toNat := by
    intro s hs; rw [widx _ _ _ _ (by rw [hk10]; omega), hk10]
  have rd : ∀ s : Word, s.toNat < 10 →
      rdW (m.arr64 IFR) (co + 10 * k + s) = wd m IFR (co.toNat + 10 * k.toNat + s.toNat) := by
    intro s hs; rw [wd_eq, ix s hs]
  -- the lookup
  have hfold : ((islice (k := .name) m cno.toNat cts.length).foldl
      (fun (mi : Std.HashMap NIdx Nat × Nat) x => (mi.1.insert x mi.2, mi.2 + 1)) (∅, 0)).1[(decI nn : NIdx)]? =
      some k.toNat := by
    have := ctorIx_last (islice m cno.toNat cts.length) ∅ 0 (decI nn) k.toNat
      (by rw [islice_length]; exact f1) (by rw [islice_get, f2]) (fun k' h1 h2 => by
        rw [islice_get]; intro e
        rw [islice_length] at h2
        exact f3 k' h1 h2 (decI_inj (hCN k' h2) hnn e))
    simpa using this
  -- the `cidx` check
  by_cases g6 : rdW (m.arr64 IFR) (co + 10 * k + 6) ≠ 0 ∧ rdW (m.arr64 IFR) (co + 10 * k + 7) ≠ j
  · rw [viCtorE.k_ifl_find_last.abort2 p n j tt np fuel co m f k hf0 g6.1 g6.2]
    refine fun _ _ _ => ⟨by decide, .inr ⟨k.toNat, hfold, f1, .inl ?_⟩⟩
    rw [rd 6 (by decide), rd 7 (by decide)] at g6
    simp only [show (6 : Word).toNat = 6 from rfl, show (7 : Word).toNat = 7 from rfl] at g6
    cases hci : cts[k.toNat].cidx with
    | none => rw [hci] at c6; exact absurd c6 g6.1
    | some ci =>
      rw [hci] at c6
      obtain ⟨-, e2⟩ := c6
      refine ⟨ci, rfl, fun hcj => g6.2 ?_⟩
      apply UInt64.toNat_inj.mp
      rw [show co.toNat + 10 * k.toNat + 7 = co.toNat + 10 * k.toNat + 6 + 1 by omega, e2.1, hcj]
  have hcidx' : ∀ ci, cts[k.toNat].cidx = some ci → ci = j.toNat := by
    intro ci hci
    rw [hci] at c6
    obtain ⟨e1, e2⟩ := c6
    have : rdW (m.arr64 IFR) (co + 10 * k + 6) ≠ 0 := by
      rw [rd 6 (by decide)]; simp only [show (6 : Word).toNat = 6 from rfl]; rw [e1]; decide
    have hj : rdW (m.arr64 IFR) (co + 10 * k + 7) = j := Classical.byContradiction fun hne => g6 ⟨this, hne⟩
    rw [rd 7 (by decide)] at hj
    simp only [show (7 : Word).toNat = 7 from rfl,
      show co.toNat + 10 * k.toNat + 7 = co.toNat + 10 * k.toNat + 6 + 1 by omega] at hj
    rw [← e2.1, hj]
  have hJ : viCtorE.k_ifl_find_last p n j tt np fuel co m (.ok (f, k)) =
      viCtorE.j1 p n tt np fuel (co + 10 * k) m := by
    by_cases g : rdW (m.arr64 IFR) (co + 10 * k + 6) = 0
    · exact viCtorE.k_ifl_find_last.arm2 p n j tt np fuel co m f k hf0 g
    · exact viCtorE.k_ifl_find_last.arm1 p n j tt np fuel co m f k hf0 g
        (Classical.byContradiction fun hne => g6 ⟨g, hne⟩)
  rw [hJ]
  -- the telescope, after the `induct` check
  have hJ2 : (∀ iw, cts[k.toNat].induct = some iw → (st.name iw).run a = .ok (decI tt, a)) →
      RefC True (viCtorE.j2 p n np fuel (co + 10 * k) m)
        (CtorPost st a cts m nn j tt np fuel cno co) (CtorErr st a cts m nn j tt np fuel cno) := by
    intro hind
    rw [viCtorE.j2.arm1]
    rcases hte : tblGetE m EID R_UNDEFINED_EXPR_INDEX (rdW (m.arr64 IFR) (co + 10 * k + 2)) with e | t
    · -- the type does not read
      rw [viCtorE.k_expr_get.none]
      intro _ _ hk
      obtain ⟨rfl, hg, -⟩ := hD.exprs.getE_rej m EID st.exprs hte hk
      rw [rd 2 (by decide)] at hg
      simp only [show (2 : Word).toNat = 2 from rfl] at hg
      rw [c3.1] at hg
      exact ⟨rfl, .inr ⟨k.toNat, hfold, f1, .inr ⟨hcidx', .inr (.inr ⟨hind, .inl ⟨_, by
        simp [getDeclD, StateD.expr, hg]; rfl, rfl⟩⟩)⟩⟩⟩
    have ht : lkW m EID (rdW (m.arr64 IFR) (co + 10 * k + 2)) = some t := by
      obtain ⟨hok, rfl⟩ := tblGetE_ok hte; simp [lkW, hok]
    rw [viCtorE.k_expr_get.arm1]
    have hexp := (lkW_expr hD a ht).1
    rw [rd 2 (by decide)] at hexp
    simp only [show (2 : Word).toNat = 2 from rfl] at hexp
    rw [c3.1] at hexp
    rcases hx : teleW n m fuel t with _ | x
    · rw [liftE_none, viCtorE.k_ind_pi_tele_len.none]; exact fun _ _ hk => absurd Err.cls_oob hk
    rw [liftE_some]
    obtain ⟨t1, -⟩ := teleW_ok m a hR n fuel t x hx
    have hw4 : (np + rdW (m.arr64 IFR) (co + 10 * k + 4)).toNat = np.toNat + cts[k.toNat].numFields := by
      rw [rd 4 (by decide)]
      simp only [show (4 : Word).toNat = 4 from rfl]
      rw [L.toNat_add_of_lt _ _ (by rw [c4.1]; have := c4.2; omega), c4.1]
    by_cases g4 : np + rdW (m.arr64 IFR) (co + 10 * k + 4) = x
    · rw [viCtorE.k_ind_pi_tele_len.arm1 p np _ m x g4]
      refine ⟨rfl, k.toNat, by rw [hkk], f1, hfold, hcidx', hind, decE t, hexp, ?_⟩
      rw [t1, ← g4, hw4]
    · rw [viCtorE.k_ind_pi_tele_len.abort1 p np _ m x g4]
      refine fun _ _ _ => ⟨by decide, .inr ⟨k.toNat, hfold, f1, .inr ⟨hcidx', .inr (.inr ⟨hind,
        .inr ⟨_, _, hexp, t1, fun hne => g4 ?_⟩⟩)⟩⟩⟩
      apply UInt64.toNat_inj.mp
      rw [hw4, hne]
  by_cases g8 : rdW (m.arr64 IFR) (co + 10 * k + 8) = 0
  · -- no `induct`
    rw [viCtorE.j1.arm2 p n tt np fuel _ m g8]
    refine hJ2 fun iw hiw => ?_
    rw [hiw] at c7
    rw [rd 8 (by decide)] at g8
    simp only [show (8 : Word).toNat = 8 from rfl] at g8
    rw [c7.1] at g8; exact absurd g8 (by decide)
  rw [viCtorE.j1.arm1 p n tt np fuel _ m g8]
  obtain ⟨iw, hiw, hiwv⟩ : ∃ iw, cts[k.toNat].induct = some iw ∧
      (wd m IFR (co.toNat + 10 * k.toNat + 9)).toNat = iw := by
    cases hiw : cts[k.toNat].induct with
    | none =>
      rw [hiw] at c7
      exfalso; apply g8
      rw [rd 8 (by decide)]; exact c7
    | some iw =>
      rw [hiw] at c7
      refine ⟨iw, rfl, ?_⟩
      rw [show co.toNat + 10 * k.toNat + 9 = co.toNat + 10 * k.toNat + 8 + 1 by omega]; exact c7.2.1
  rcases hle : tblGetE m NID R_UNDEFINED_NAME_INDEX (rdW (m.arr64 IFR) (co + 10 * k + 9)) with e | x
  · -- the `induct` does not read
    rw [viCtorE.k_name_get.none]
    intro _ _ hk
    obtain ⟨rfl, hg, -⟩ := hD.names.getE_rej m NID st.names hle hk
    rw [rd 9 (by decide)] at hg
    simp only [show (9 : Word).toNat = 9 from rfl] at hg
    rw [hiwv] at hg
    exact ⟨rfl, .inr ⟨k.toNat, hfold, f1, .inr ⟨hcidx', .inr (.inl ⟨iw, _, hiw, by
      simp [StateD.name, hg]; rfl, rfl⟩)⟩⟩⟩
  have hl : lkW m NID (rdW (m.arr64 IFR) (co + 10 * k + 9)) = some x := by
    obtain ⟨hok, rfl⟩ := tblGetE_ok hle; simp [lkW, hok]
  obtain ⟨hnm, hx32⟩ := lkW_name hD a hl
  rw [rd 9 (by decide)] at hnm
  simp only [show (9 : Word).toNat = 9 from rfl] at hnm
  rw [hiwv] at hnm
  by_cases gt : x = tt
  · rw [viCtorE.k_name_get.arm1 p n tt np fuel _ m x gt]
    refine hJ2 fun iw' hiw' => ?_
    rw [hiw] at hiw'; cases hiw'
    rw [hnm, gt]
  · rw [viCtorE.k_name_get.abort1 p n tt np fuel _ m x gt]
    exact fun _ htt _ => ⟨by decide, .inr ⟨k.toNat, hfold, f1, .inr ⟨hcidx',
      .inl ⟨iw, _, hiw, hnm, fun he => gt (decI_inj hx32 htt he)⟩⟩⟩⟩

/-! ## `vi_rec_idx` -/

/-- **`vi_rec_idx`'s ok half**: the memory unchanged, and every type from `j` on named `T` has a
sort telescope of `nP + nI` binders, if any. -/
structure RecIdxPost (m : Mem) (a : AState) (T ni np tn tyn tyt fuel j : Word) (v : Word × Mem) :
    Prop where
  mem : v.2 = m
  idx : ∀ k, j.toNat ≤ k → k < tn.toNat → wd m IFL (tyn.toNat + k) = T →
    ∃ o, (piSortTeleLen? fuel.toNat (decE (wd m IFL (tyt.toNat + k)))).run a = .ok (o, a) ∧
      ∀ x, o = some x → np.toNat + ni.toNat = x

/-- **`vi_rec_idx`'s error half**: a class-`≠ 0` error is the indices check failing at the first
type `k ≥ j` named `T` whose telescope disagrees, the earlier ones named `T` agreeing. -/
def RecIdxFail (m : Mem) (a : AState) (T ni np tn tyn tyt fuel j : Word) (e : Err) : Prop :=
  e.cls ≠ 0 → e = .abort R_RECURSOR_DECLARES_INDICES ∧
    ∃ k, j.toNat ≤ k ∧ k < tn.toNat ∧ wd m IFL (tyn.toNat + k) = T ∧
      (∀ k', j.toNat ≤ k' → k' < k → wd m IFL (tyn.toNat + k') = T → ∃ o,
        (piSortTeleLen? fuel.toNat (decE (wd m IFL (tyt.toNat + k')))).run a = .ok (o, a) ∧
          ∀ x, o = some x → np.toNat + ni.toNat = x) ∧
      ∃ x, (piSortTeleLen? fuel.toNat (decE (wd m IFL (tyt.toNat + k)))).run a = .ok (some x, a) ∧
        np.toNat + ni.toNat ≠ x

/-- **`vi_rec_idx`, both outcomes.** -/
theorem recIdx_ref {m : Mem} {a : AState} (hR : ArenaR m a) {T ni np tn tyn tyt fuel : Word}
    (hnp : np.toNat < 10 ^ 18) (hni : ni.toNat < 10 ^ 18) (hb : tyn.toNat + tn.toNat ≤ 2 ^ 63) (hb' : tyt.toNat + tn.toNat ≤ 2 ^ 63) (p : Prog) :
    ∀ n j, RefC True (recIdxE p n m T ni np tn tyn tyt fuel j)
      (RecIdxPost m a T ni np tn tyn tyt fuel j) (RecIdxFail m a T ni np tn tyn tyt fuel j) := by
  intro n
  induction n with
  | zero => intro j; simp only [recIdxE, RefC_error]; exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n ih =>
    intro j
    by_cases hle : tn ≤ j
    · rw [recIdxE.arm1 p n m T ni np tn tyn tyt fuel j hle]
      exact ⟨rfl, fun k h1 h2 => by have := UInt64.le_iff_toNat_le.mp hle; omega⟩
    have hjn := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hle)
    have hj1 := L.toNat_add_one_of_word_lt j tn (UInt64.not_le.mp hle)
    have ex1 : rdW (m.arr64 IFL) (tyn + j) = wd m IFL (tyn.toNat + j.toNat) := by
      rw [wd_eq, L.toNat_add_of_lt _ _ (by omega)]
    have ex2 : rdW (m.arr64 IFL) (tyt + j) = wd m IFL (tyt.toNat + j.toNat) := by
      rw [wd_eq, L.toNat_add_of_lt _ _ (by omega)]
    -- the rest of the loop, given the check at `j`
    have hrest : (wd m IFL (tyn.toNat + j.toNat) = T → ∃ o,
        (piSortTeleLen? fuel.toNat (decE (wd m IFL (tyt.toNat + j.toNat)))).run a = .ok (o, a) ∧
          ∀ x, o = some x → np.toNat + ni.toNat = x) →
        RefC True (recIdxE.j1 p n T ni np tn tyn tyt fuel j m)
          (RecIdxPost m a T ni np tn tyn tyt fuel j) (RecIdxFail m a T ni np tn tyn tyt fuel j) := by
      intro hpre
      rw [recIdxE.j1.arm1]
      have ih1 := ih (j + 1)
      rcases h2 : recIdxE p n m T ni np tn tyn tyt fuel (j + 1) with e | ⟨u, m₁⟩ <;> rw [h2] at ih1
      · rw [recIdxE.k_vi_rec_idx.none]
        intro _ hk
        obtain ⟨he, k, k1, k2, k3, k4, k5⟩ := ih1 trivial hk
        rw [hj1] at k1
        refine ⟨he, k, by omega, k2, k3, fun k' h1 h2 h3 => ?_, k5⟩
        by_cases hkj : k' = j.toNat
        · subst hkj; exact hpre h3
        · exact k4 k' (by rw [hj1]; omega) h2 h3
      · obtain ⟨rfl, ih2⟩ := ih1
        rw [recIdxE.k_vi_rec_idx.arm1]
        refine ⟨rfl, fun k h1 h2 h3 => ?_⟩
        by_cases hkj : k = j.toNat
        · subst hkj; exact hpre h3
        · exact ih2 k (by rw [hj1]; omega) h2 h3
    by_cases hT : rdW (m.arr64 IFL) (tyn + j) = T
    · rw [recIdxE.arm2 p n m T ni np tn tyn tyt fuel j hle hT]
      rw [ex1] at hT
      rcases hs : sortTeleW n m fuel (rdW (m.arr64 IFL) (tyt + j)) with _ | ⟨ok, kk⟩
      · rw [liftE_none, recIdxE.k_pi_sort_tele_len.none]
        exact fun _ hk => absurd Err.cls_oob hk
      rw [liftE_some]
      rw [ex2] at hs
      obtain ⟨s1, -⟩ := sortTeleW_ok m a hR n fuel _ ok kk hs
      by_cases h0 : ok = 0
      · rw [recIdxE.k_pi_sort_tele_len.arm2 p n T ni np tn tyn tyt fuel j m ok kk h0]
        exact hrest fun _ => ⟨_, s1, fun x hx => by rw [ite_eq_left h0] at hx; cases hx⟩
      by_cases hx : np + ni = kk
      · rw [recIdxE.k_pi_sort_tele_len.arm1 p n T ni np tn tyn tyt fuel j m ok kk h0 hx]
        exact hrest fun _ => ⟨_, s1, fun x hx' => by
          simp only [h0, ite_false, Option.some.injEq] at hx'
          rw [← hx', ← hx, L.toNat_add_of_lt _ _ (by omega)]⟩
      · rw [recIdxE.k_pi_sort_tele_len.abort1 p n T ni np tn tyn tyt fuel j m ok kk h0 hx]
        intro _ _
        refine ⟨rfl, j.toNat, Nat.le_refl _, hjn, hT, fun k' h1 h2 => by omega, kk.toNat, ?_, ?_⟩
        · rw [s1, ite_eq_right h0]
        · intro he
          apply hx
          apply UInt64.toNat_inj.mp
          rw [L.toNat_add_of_lt _ _ (by omega), he]
    · rw [recIdxE.arm3 p n m T ni np tn tyn tyt fuel j hle hT]
      rw [ex1] at hT
      exact hrest fun h' => absurd h' hT

/-! ## `ifl_eq`, `vi_all_go` -/

/-- **`ifl_eq`**: `1` exactly when `IFL[a + j‥a + l)` and `IFL[b + j‥b + l)` agree. -/
theorem iflEqW_facts : ∀ (n : Nat) (m : Mem) (a b l j u : Word), iflEqW n m a b l j = some u →
    a.toNat + l.toNat < 2 ^ 64 → b.toNat + l.toNat < 2 ^ 64 →
    (u ≠ 0 ↔ ∀ k, j.toNat ≤ k → k < l.toNat → wd m IFL (a.toNat + k) = wd m IFL (b.toNat + k)) := by
  intro n
  induction n with
  | zero => intro m a b l j u h; simp [iflEqW] at h
  | succ n ih =>
    intro m a b l j u h ha hb
    by_cases hle : l ≤ j
    · rw [iflEqW.arm1 n m a b l j hle] at h
      cases h
      have := UInt64.le_iff_toNat_le.mp hle
      exact ⟨fun _ k h1 h2 => by omega, fun _ => by decide⟩
    have hj := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hle)
    have hj1 := L.toNat_add_one_of_word_lt j l (UInt64.not_le.mp hle)
    have ea : rdW (m.arr64 IFL) (a + j) = wd m IFL (a.toNat + j.toNat) := by
      rw [wd_eq, L.toNat_add_of_lt _ _ (by omega)]
    have eb : rdW (m.arr64 IFL) (b + j) = wd m IFL (b.toNat + j.toNat) := by
      rw [wd_eq, L.toNat_add_of_lt _ _ (by omega)]
    by_cases hne : rdW (m.arr64 IFL) (a + j) ≠ rdW (m.arr64 IFL) (b + j)
    · rw [iflEqW.arm2 n m a b l j hle hne] at h
      cases h
      rw [ea, eb] at hne
      exact ⟨fun h0 => absurd rfl h0, fun hall => absurd (hall j.toNat (Nat.le_refl _) hj) hne⟩
    have heq : rdW (m.arr64 IFL) (a + j) = rdW (m.arr64 IFL) (b + j) := Classical.byContradiction hne
    rw [iflEqW.arm3 n m a b l j hle heq] at h
    rw [ih m a b l (j + 1) u h ha hb, hj1]
    rw [ea, eb] at heq
    constructor
    · intro hall k h1 h2
      by_cases hk : k = j.toNat
      · subst hk; exact heq
      · exact hall k (by omega) h2
    · intro hall k h1 h2
      exact hall k (by omega) h2

/-- A record's `all` list resolves (to something other than the block's type names `TN`), and so
does its own name. -/
def AllBad (st : StateD) (a : AState) (TN : List NIdx) (al : List Nat) (nm : Nat) : Prop :=
  ∃ an, (al.mapM st.name).run a = .ok (an, a) ∧ an ≠ TN ∧ ∃ h, (st.name nm).run a = .ok (h, a)

/-- A failing `mapM` of name reads fails with a reject. -/
theorem mapM_name_cls (st : StateD) (a : AState) :
    ∀ (l : List Nat) {ce : CheckError}, (l.mapM st.name).run a = .error ce → twinCls ce = 1 := by
  intro l
  induction l with
  | nil => intro ce h; cases h
  | cons x xs ih =>
    intro ce h
    rw [List.mapM_cons] at h
    cases hx : st.names.get? x with
    | none =>
      have h1 : (st.name x).run a = .error (.invalid s!"undefined name index {x}") := by
        simp [StateD.name, hx]; rfl
      rw [StateT.run_bind, h1] at h
      cases h; rfl
    | some v =>
      have h1 : (st.name x).run a = .ok (v, a) := by simp [StateD.name, hx]; rfl
      rw [run_bind _ _ a _ h1] at h
      cases h2 : (xs.mapM st.name).run a with
      | error e => rw [StateT.run_bind, h2] at h; cases h; exact ih h2
      | ok q =>
        obtain ⟨vs, a'⟩ := q
        rw [StateT.run_bind, h2] at h; cases h

/-- A record's `all` list stops `allMismatchD` at it: the mismatch (`AllBad`), or one of its reads
misses (its `all` list, or, on a mismatch, its own name): a reject in the monad. -/
def AllStop (st : StateD) (a : AState) (TN : List NIdx) (al : List Nat) (nm : Nat) : Prop :=
  AllBad st a TN al nm ∨ (∃ ce, (al.mapM st.name).run a = .error ce ∧ twinCls ce = 1) ∨
    ∃ an, (al.mapM st.name).run a = .ok (an, a) ∧ an ≠ TN ∧
      ∃ ce, (st.name nm).run a = .error ce ∧ twinCls ce = 1

/-- **`vi_all_go`'s ok half**: the scratch pool grown, and every record from `j` on lists the
block's type names `TN`. -/
structure AllGoPost (st : StateD) (a : AState) {α : Type} (xs : List α) (al : α → List Nat)
    (TN : List NIdx) (m : Mem) (j : Word) (v : Word × Mem) : Prop where
  ext : IExt m v.2
  top : TopOK v.2
  all : ∀ k (hk : k < xs.length), j.toNat ≤ k → ((al xs[k]).mapM st.name).run a = .ok (TN, a)

/-- **`vi_all_go`'s error half**: an error of class `≠ 0` is a reject, at the first record
`k ≥ j` whose `all` is not the block's type names `TN` or does not read (`AllStop`). -/
def AllGoErr (st : StateD) (a : AState) {α : Type} (xs : List α) (al : α → List Nat)
    (nm : α → Nat) (TN : List NIdx) (j : Word) (e : Err) : Prop :=
  e.cls ≠ 0 → e.cls = 1 ∧
    ∃ k, ∃ hk : k < xs.length, j.toNat ≤ k ∧
      (∀ k' (hk' : k' < k), j.toNat ≤ k' → ((al (xs[k']'(by omega))).mapM st.name).run a = .ok (TN, a)) ∧
      AllStop st a TN (al xs[k]) (nm xs[k])

/-- **`vi_all_go`, both outcomes**: the twin's `allMismatchD` loop over one record list (at `o`,
13 words each; its `all` slice at words `11`, `12`, its name at word `0`), against the block's
type names `IFL[tyn‥tyn + tn)`. -/
theorem allGo_ref {m₀ : Mem} {st : StateD} (hD : StateDR m₀ st) (a : AState)
    {α : Type} (xs : List α) (al : α → List Nat) (nm : α → Nat) {o cnt tyn tn : Word}
    (hF : ∀ k (hk : k < xs.length), (wd m₀ IFR (o.toNat + 13 * k + 12)).toNat = (al xs[k]).length ∧
      NumsF m₀ (wd m₀ IFR (o.toNat + 13 * k + 11)).toNat (al xs[k]) ∧
      NumW (wd m₀ IFR (o.toNat + 13 * k)) (nm xs[k]))
    (hlen : cnt.toNat = xs.length) (hbnd : o.toNat + 13 * xs.length < 2 ^ 63)
    (htyn : 1 ≤ tyn.toNat) (htyb : tyn.toNat + tn.toNat ≤ topN m₀ IFL + 1)
    (hTNw : ∀ i, i < tn.toNat → (wd m₀ IFL (tyn.toNat + i)).toNat < 2 ^ 32) (p : Prog) (f : Word) :
    ∀ n (m : Mem) (j : Word), IExt m₀ m → TopOK m →
      RefC (closedNV p _root_.L.Checker.nvFns = true) (viAllGoE p n m o cnt tyn tn f j)
        (AllGoPost st a xs al (islice m₀ tyn.toNat tn.toNat) m j)
        (AllGoErr st a xs al nm (islice m₀ tyn.toNat tn.toNat) j) := by
  intro n
  induction n with
  | zero => intro m j _ _; simp only [viAllGoE, RefC_error]; exact fun _ hk => absurd Err.cls_outOfFuel hk
  | succ n ih =>
    intro m j hE hT
    by_cases hle : cnt ≤ j
    · rw [viAllGoE.arm1 p n m o cnt tyn tn f j hle]
      exact ⟨IExt.refl _, hT, fun k hk hjk => by have := UInt64.le_iff_toNat_le.mp hle; omega⟩
    have hjn := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hle)
    have hj1 := L.toNat_add_one_of_word_lt j cnt (UInt64.not_le.mp hle)
    have hk : j.toNat < xs.length := by omega
    obtain ⟨f12, ⟨n1, n2, n3⟩, f0⟩ := hF j.toNat hk
    have hq : ∀ s : Word, s.toNat < 13 → (o + 13 * j + s).toNat = o.toNat + 13 * j.toNat + s.toNat :=
      fun s hs => widx _ _ _ _ (by simp; omega)
    have hq0 : (o + 13 * j).toNat = o.toNat + 13 * j.toNat := by
      have := hq 0 (by decide); simpa using this
    rw [viAllGoE.arm2 p n m o cnt tyn tn f j hle]
    rcases ha : allocW m IFL 0 with _ | ⟨lo, m₁⟩
    · rw [liftE_none, viAllGoE.k_ifl_alloc.none]; exact fun _ hk => absurd Err.cls_oob hk
    rw [liftE_some, viAllGoE.k_ifl_alloc.arm1]
    obtain ⟨a1, a2, a3, a4⟩ := allocW_ok hT ha
    simp only [show (0 : Word).toNat = 0 from rfl, Nat.add_zero] at a4
    have hE₁ := hE.trans a1
    have r11 : rdW (m₁.arr64 IFR) (o + 13 * j + 11) = wd m₀ IFR (o.toNat + 13 * j.toNat + 11) := by
      rw [wd_eq, hq 11 (by decide), hE₁.wdR]; rfl
    have r12 : rdW (m₁.arr64 IFR) (o + 13 * j + 12) = wd m₀ IFR (o.toNat + 13 * j.toNat + 12) := by
      rw [wd_eq, hq 12 (by decide), hE₁.wdR]; rfl
    rw [r11, r12]
    have hI := viIdsGo_ref (G := closedNV p _root_.L.Checker.nvFns = true) p hD a (al xs[j.toNat])
      n1 f12 (fun c hc => (n3 c hc).1) n m₁ 0 hE₁ a2 (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))
      (by rw [f12]; exact n2)
    rcases hg : viIdsGoE p n m₁ (wd m₀ IFR (o.toNat + 13 * j.toNat + 11))
        (wd m₀ IFR (o.toNat + 13 * j.toNat + 12)) 0 with e | ⟨u0, m₂⟩
    · -- the record's `all` does not read
      rw [hg] at hI
      rw [viAllGoE.k_vi_ids_go.none]
      intro hG hc0
      obtain ⟨ce, hce, hc⟩ := hI hG hc0
      simp only [show (0 : Word).toNat = 0 from rfl, List.drop_zero] at hce
      have h1 := mapM_name_cls st a _ hce
      exact ⟨by rw [← hc, h1], j.toNat, hk, Nat.le_refl _, fun k' _ h1 => by omega,
        .inr (.inl ⟨ce, hce, h1⟩)⟩
    rw [hg] at hI
    have hn₁ := n2
    rw [← f12] at hn₁
    obtain ⟨i1, i2, i3, i4⟩ := hI
    dsimp only at i1 i2 i3 i4
    simp only [show (0 : Word).toNat = 0 from rfl, Nat.sub_zero, f12] at i3 i4
    have hE₂ := hE₁.trans i1
    -- the record's `all`, resolved: the slice the model pushed at `lo`
    have hAN : ((al xs[j.toNat]).mapM st.name).run a =
        .ok (islice m₂ lo.toNat (al xs[j.toNat]).length, a) := by
      refine mapM_run_idx _ a _ _ (islice_length _ _ _) (fun c hc => ?_)
      have := i4 c (Nat.zero_le _) hc
      rw [a4, ← a3] at this
      rw [islice_get]
      have hn := n3 c hc
      rw [← hn.1]
      rw [lkW_congr (hE₁.tbl NID (.inl rfl)), hE₁.keep _ (by omega) (by omega)] at this
      exact (lkW_name hD a this).1
    have hANw : ∀ c, c < (al xs[j.toNat]).length → (wd m₂ IFL (lo.toNat + c)).toNat < 2 ^ 32 := by
      intro c hc
      have := i4 c (Nat.zero_le _) hc
      rw [lkW_congr (hE₁.tbl NID (.inl rfl)), hE₁.keep _ (by omega) (by omega), a4, ← a3] at this
      exact (lkW_name hD a this).2
    have hTN₂ : ∀ i, i < tn.toNat → wd m₂ IFL (tyn.toNat + i) = wd m₀ IFL (tyn.toNat + i) :=
      fun i hi => hE₂.keep _ (by omega) (by omega)
    -- the rest, given the comparison's outcome `u`
    have hrest : ∀ u : Word, (u ≠ 0 ↔ ((al xs[j.toNat]).mapM st.name).run a =
          .ok (islice m₀ tyn.toNat tn.toNat, a)) →
        RefC (closedNV p _root_.L.Checker.nvFns = true) (viAllGoE.j1 p n o cnt tyn tn f j (o + 13 * j) u m₂)
          (AllGoPost st a xs al (islice m₀ tyn.toNat tn.toNat) m j)
          (AllGoErr st a xs al nm (islice m₀ tyn.toNat tn.toNat) j) := by
      intro u hu
      by_cases hu0 : u = 0
      · rw [viAllGoE.j1.arm1 p n o cnt tyn tn f j _ u m₂ hu0]
        rw [wd_eq, hq0, hE₂.wdR]
        have hD₂ := hD.frame hE₂.frame (by decide) (by decide) (by decide) (by decide) (by decide)
        rcases hle : tblGetE m₂ NID R_UNDEFINED_NAME_INDEX (wd m₀ IFR (o.toNat + 13 * j.toNat)) with e | x
        · -- the record's own name does not read
          rw [viAllGoE.k_name_get.none]
          intro _ hc0
          obtain ⟨rfl, hg, -⟩ := hD₂.names.getE_rej m₂ NID st.names hle hc0
          rw [f0.1] at hg
          refine ⟨rfl, j.toNat, hk, Nat.le_refl _, fun k' _ h1 => by omega, .inr (.inr ⟨_, hAN,
            fun he => hu.mpr (by rw [← he]; exact hAN) hu0, _, by simp [StateD.name, hg]; rfl, rfl⟩)⟩
        have hl : lkW m₂ NID (wd m₀ IFR (o.toNat + 13 * j.toNat)) = some x := by
          obtain ⟨hok, rfl⟩ := tblGetE_ok hle; simp [lkW, hok]
        have hnm := (lkW_name hD₂ a hl).1
        rw [f0.1] at hnm
        have hbad : AllBad st a (islice m₀ tyn.toNat tn.toNat) (al xs[j.toNat]) (nm xs[j.toNat]) :=
          ⟨_, hAN, fun he => hu.mpr (by rw [← he]; exact hAN) hu0, _, hnm⟩
        by_cases hf : f = 0
        · rw [viAllGoE.k_name_get.abort1 p f x hf]
          exact fun _ _ => ⟨by decide, j.toNat, hk, Nat.le_refl _, fun k' hk' h1 => by omega, .inl hbad⟩
        · rw [viAllGoE.k_name_get.abort2 p f x hf]
          exact fun _ _ => ⟨by decide, j.toNat, hk, Nat.le_refl _, fun k' hk' h1 => by omega, .inl hbad⟩
      · rw [viAllGoE.j1.arm2 p n o cnt tyn tn f j _ u m₂ hu0]
        have hok := hu.mp hu0
        have ih1 := ih m₂ (j + 1) hE₂ i2
        rcases h1 : viAllGoE p n m₂ o cnt tyn tn f (j + 1) with e | ⟨u', m₃⟩ <;> rw [h1] at ih1
        · rw [viAllGoE.k_vi_all_go.none]
          intro hG hc
          obtain ⟨he, k, hk', hjk, hpre, hb⟩ := ih1 hG hc
          rw [hj1] at hjk
          refine ⟨he, k, hk', by omega, fun k' hk'' h1 => ?_, hb⟩
          by_cases hkj : k' = j.toNat
          · subst hkj; exact hok
          · exact hpre k' hk'' (by rw [hj1]; omega)
        · rw [viAllGoE.k_vi_all_go.arm1]
          obtain ⟨e1, e2, e3⟩ := ih1
          refine ⟨a1.trans (i1.trans e1), e2, fun k hk' hjk => ?_⟩
          by_cases hkj : k = j.toNat
          · subst hkj; exact hok
          · exact e3 k hk' (by rw [hj1]; omega)
    have r12' : rdW (m₂.arr64 IFR) (o + 13 * j + 12) = wd m₀ IFR (o.toNat + 13 * j.toNat + 12) := by
      rw [wd_eq, hq 12 (by decide), hE₂.wdR]; rfl
    have hANe : ∀ L : List NIdx, ((al xs[j.toNat]).mapM st.name).run a = .ok (L, a) ↔
        islice (k := .name) m₂ lo.toNat (al xs[j.toNat]).length = L := by
      intro L; rw [hAN]
      constructor
      · intro h; cases h; rfl
      · intro h; rw [h]
    by_cases h12 : rdW (m₂.arr64 IFR) (o + 13 * j + 12) = tn
    · rw [viAllGoE.k_vi_ids_go.arm1 p n o cnt tyn tn f j _ lo u0 m₂ h12]
      have hlt : (al xs[j.toNat]).length = tn.toNat := by rw [← f12, ← r12', h12]
      have hlo : lo.toNat + tn.toNat < 2 ^ 64 := by
        have := i2.1; have := i2.2; omega
      have hty : tyn.toNat + tn.toNat < 2 ^ 64 := by
        have := i2.1; have := i2.2; have := hE₂.top; omega
      rcases he : iflEqW n m₂ lo tyn tn 0 with _ | u
      · rw [liftE_none, viAllGoE.k_ifl_eq.none]; exact fun _ hk => absurd Err.cls_oob hk
      rw [liftE_some, viAllGoE.k_ifl_eq.arm1]
      apply hrest u
      rw [iflEqW_facts n m₂ lo tyn tn 0 u he hlo hty, hANe, hlt]
      constructor
      · intro hw
        apply List.ext_getElem (by simp only [islice_length])
        intro k h1 h2
        rw [islice_length] at h1
        rw [islice_get, islice_get, hw k (Nat.zero_le _) h1, hTN₂ k h1]
      · intro hl k _ hk
        have := List.getElem_of_eq hl (by rw [islice_length]; exact hk)
        rw [islice_get, islice_get] at this
        rw [hTN₂ k hk]
        exact decI_inj (hANw k (by omega)) (hTNw k hk) this
    · rw [viAllGoE.k_vi_ids_go.arm2 p n o cnt tyn tn f j _ lo u0 m₂ h12]
      apply hrest 0
      rw [hANe]
      refine ⟨fun h => absurd rfl h, fun h => absurd ?_ h12⟩
      have := congrArg List.length h
      rw [islice_length, islice_length] at this
      apply UInt64.toNat_inj.mp
      rw [r12', f12, this]

end L.Front.Ind
