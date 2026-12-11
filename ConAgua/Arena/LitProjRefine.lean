module

public import ConAgua.Arena.LitProjSpec
public import ConAgua.Arena.EnvFlags
public import ConAgua.Arena.WhnfProjRefine
import ConAgua.Arena.WhnfProjRefine2
import ConAgua.Arena.RecLayout.TblDec
import ConAgua.Arena.ErecVocab
import ConAgua.Arena.WhnfDeltaRefine
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import all ConAgua.Arena.LitProj

@[expose] public section

/-!
# `lit_proj` refines `litProj?` (lane `ronsync17`, helper `ronsync17-core`)

The literal projection (lean4#16917) and the old string-literal rule's expansion: the specs of
`LitProjSpec.lean`, proved here from the program's functions.
-/

open ConRon.Arena
open Std.WP
open scoped Lean.Order

set_option experimental.vcgen true

namespace L.Arena

/-- What `lit_proj`'s refinement needs of a program: its functions and their callees. -/
structure LitProjProg (p : Prog) : Prop where
  flags : EnvFlagsProg p
  litProj : p.lookup "lit_proj" = some litProjL
  byteLitStored : p.lookup "byte_lit_stored" = some byteLitStoredL
  projp : ProjProg p
  projTableOk : p.lookup "proj_table_ok" = some projTableOkL
  strTableOk : p.lookup "str_table_ok" = some strTableOkL
  byteTableOk : p.lookup "byte_table_ok" = some byteTableOkL
  pinAt : p.lookup "pin_at" = some pinAtL

/-! ## `proj_table_ok`, `str_table_ok`, `byte_table_ok` -/

/-- **`proj_table_ok` is its model** (generated). -/
l_model projTableOk_specW (p : Prog) (hp : p.lookup "proj_table_ok" = some projTableOkL)
  fns [hp ↦ projTableOkW]
  specs [callW_spec p n "find_proj"]
  grind [arena_grind] extra [ld64_rdT_spec, evalE_tld, tld]

/-! ## `byte_lit_stored` -/

/-- **`byte_lit_stored` is its model** (generated). -/
l_model byteLitStored_specW (p : Prog) (hp : p.lookup "byte_lit_stored" = some byteLitStoredL)
  fns [hp ↦ byteLitStoredW]
  specs [callW_spec p n "lits_stored"]
  grind [arena_grind]

/-- **`str_table_ok` is its model** (generated). -/
l_model strTableOk_specW (p : Prog) (hp : p.lookup "str_table_ok" = some strTableOkL)
  fns [hp ↦ strTableOkW]
  specs [callW_spec p n "pin_at", callW_spec p n "proj_table_ok"]
  grind [arena_grind]

/-- **`byte_table_ok` is its model** (generated). -/
l_model byteTableOk_specW (p : Prog) (hp : p.lookup "byte_table_ok" = some byteTableOkL)
  fns [hp ↦ byteTableOkW]
  specs [callW_spec p n "pin_at", callW_spec p n "proj_table_ok"]
  grind [arena_grind]

/-- **`proj_table_ok(vis, t, i, ctor, np, nf)` is `projTableOk`**, a read: `find_proj`, then the
table record's four words. -/
@[refines ConRon.Arena.projTableOk]
theorem projTableOk_word {p : Prog} (hp : LitProjProg p) (n : Nat) (s₀ : St) {fe : IFEnv}
    (vis t i ctor np nf : Word) (hE : EnvR s₀.mem vis fe) (hsz : (s₀.mem.arr64 EREC).size < 2 ^ 63)
    (hc : HW ctor) :
    ⦃fun s => s = s₀⦄ invoke p (exec p n) "proj_table_ok" [vis, t, i, ctor, np, nf]
    ⦃fun r s' => LocEq s' s₀ ∧ s'.mem = s₀.mem ∧
      decBool r = projTableOk fe (decI t) i.toNat (decI ctor) np.toNat nf.toNat; ⊤⦄ := by
  refine triple_post (projTableOk_specW p hp.projTableOk n s₀ vis t i ctor np nf)
    fun r s ⟨hL, hm⟩ => ⟨hL, ?_⟩
  cases n with
  | zero => rw [projTableOkW.eq_1] at hm; cases hm
  | succ n =>
  rw [projTableOkW.eq_2] at hm
  rcases c1 : callW p n "find_proj" [vis, t, i] s₀.mem with _ | ⟨r₁, m₁⟩
  · rw [c1] at hm; cases hm
  rw [c1] at hm
  cases n with
  | zero => rw [callW_zero] at c1; cases c1
  | succ n =>
  obtain ⟨s₁, hs₁, -, hW⟩ := triple_of_callW (s₀ := ⟨s₀.mem, Locals.init []⟩)
    (findProj_spec p hp.projp n _ vis t i) c1
  rw [hs₁] at hW
  obtain ⟨hm₁, -, hfx, hfound⟩ := findProj_word p hp.projp n ⟨s₀.mem, Locals.init []⟩ vis t i hE hsz
    (s' := ⟨m₁, Locals.init []⟩) hW
  have e₁ : m₁ = s₀.mem := hm₁
  subst e₁
  simp only [projTableOkW.k_find_proj, L.Ind.erRd_foldN] at hm
  unfold projTableOk
  rw [hfx]
  by_cases f : r₁.headD 0 = 0
  · rw [ite_eq_left f] at hm
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨hr, hm⟩ := hm
    refine ⟨hm.symm, ?_⟩
    have hde : decEntry (erecP s₀.mem) (r₁.headD 0) (r₁.tail.headD 0) i.toNat = none := by
      unfold decEntry; rw [ite_eq_left f]
    rw [hde, decBool, ← hr]; rfl
  rw [ite_eq_right f] at hm
  obtain ⟨tbl, hdt, -⟩ := hfound f
  have hde : decEntry (erecP s₀.mem) (r₁.headD 0) (r₁.tail.headD 0) i.toNat = some (tbl.entry i.toNat) := by
    unfold decEntry; rw [ite_eq_right f, hdt]; rfl
  rw [hde]
  obtain ⟨hlp, hnp, hw6, hctor, hnf⟩ := decTbl_words (erRdOK s₀.mem) hdt
  simp only [IProjTable.entry]
  rw [hctor, hnp, hnf, decI_beq _ _ hw6 hc]
  have hlpE : tbl.levelParams.isEmpty = decide (erRd s₀.mem (r₁.tail.headD 0 + ProjTbl.lpsLen) = 0) := by
    rw [Bool.eq_iff_iff, List.isEmpty_iff, decide_eq_true_iff, ← List.length_eq_zero_iff, hlp]
    constructor
    · intro h; exact UInt64.toNat_inj.mp (by simpa using h)
    · intro h; rw [h]; rfl
  rw [hlpE]
  by_cases c1 : erRd s₀.mem (r₁.tail.headD 0 + ProjTbl.ctor) = ctor <;>
  by_cases c2 : erRd s₀.mem (r₁.tail.headD 0 + ProjTbl.numParams) = np <;>
  by_cases c3 : erRd s₀.mem (r₁.tail.headD 0 + ProjTbl.numFields) = nf <;>
  by_cases c4 : erRd s₀.mem (r₁.tail.headD 0 + ProjTbl.lpsLen) = 0 <;>
  simp only [c1, c2, c3, c4, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hm
  all_goals obtain ⟨hr, hmm⟩ := Prod.mk.inj (Option.some.inj hm)
  all_goals refine ⟨hmm.symm, ?_⟩
  all_goals unfold decBool
  all_goals rw [← hr]
  all_goals grind

/-- **`str_table_ok(vis)` is `strTableOk`**, a read. -/
@[refines ConRon.Arena.strTableOk]
theorem strTableOk_ok (p : Prog) (hp : LitProjProg p) : StrTableOkOK p := by
  intro n s₀ a₀ dn vis fe M eb hS
  refine triple_post (strTableOk_specW p hp.strTableOk n s₀ vis) fun r s ⟨hL, hm⟩ => ⟨hL, ?_⟩
  cases n with
  | zero => rw [strTableOkW.eq_1] at hm; cases hm
  | succ n =>
  rw [strTableOkW.eq_2] at hm
  rcases c1 : callW p n "pin_at" [5] s₀.mem with _ | ⟨r₁, m₁⟩
  · rw [c1] at hm; cases hm
  rw [c1] at hm
  obtain ⟨e₁, -, -, H1⟩ := callW_pinAt p hp.pinAt n s₀.mem 5 r₁ m₁ c1
  subst e₁
  simp only [strTableOkW.k_pin_at] at hm
  rcases c2 : callW p n "pin_at" [52] s₀.mem with _ | ⟨r₂, m₂⟩
  · rw [c2] at hm; cases hm
  rw [c2] at hm
  obtain ⟨e₂, -, hr₂⟩ := callW_pinAtLit p hp.pinAt n s₀.mem 52 r₂ m₂ c2
  subst e₂
  simp only [strTableOkW.k_pin_at_2] at hm
  rcases c3 : callW p n "proj_table_ok" [vis, r₁.headD 0, 1, r₂.headD 0, 0, 2] s₀.mem with _ | ⟨r₃, m₃⟩
  · rw [c3] at hm; cases hm
  rw [c3] at hm
  simp only [strTableOkW.k_proj_table_ok, Option.some.injEq, Prod.mk.injEq] at hm
  obtain ⟨hr, hm⟩ := hm
  have hcw : HW (r₂.headD 0) := by rw [hr₂]; exact hS.pins.lits_lt 0 (by decide)
  obtain ⟨s₃, hs₃, -, hm₃, hres⟩ := triple_of_callW (s₀ := ⟨s₀.mem, Locals.init []⟩)
    (projTableOk_word hp n _ vis _ 1 _ 0 2 hS.env hS.erec hcw) c3
  refine ⟨hm.symm.trans (hs₃.symm.trans hm₃), ?_⟩
  have e1 : (pinAt 5).run a₀ = .ok (decI (r₁.headD 0), a₀) := by rw [H1]; exact pinAt_run hS.pins 5 (by decide)
  have e2 : (pinAt 52).run a₀ = .ok (decI (r₂.headD 0), a₀) := by
    rw [hr₂]; exact pinAt_runLit hS.pins 52 (by decide) (by decide)
  simp only [strTableOk, pinString, PIN_STRING, pinStringOfByteArray, PIN_STRING_OF_BYTE_ARRAY, StateT.run_bind, e1, e2, except_ok_bind]
  have hres' := hres
  simp only [UInt64.toNat_ofNat] at hres'
  rw [← hres']
  simp only [decBool, hr]
  rfl

/-- **`byte_table_ok(vis)` is `byteTableOk`**, a read. -/
@[refines ConRon.Arena.byteTableOk]
theorem byteTableOk_ok (p : Prog) (hp : LitProjProg p) : ByteTableOkOK p := by
  intro n s₀ a₀ dn vis fe M eb hS
  refine triple_post (byteTableOk_specW p hp.byteTableOk n s₀ vis) fun r s ⟨hL, hm⟩ => ⟨hL, ?_⟩
  cases n with
  | zero => rw [byteTableOkW.eq_1] at hm; cases hm
  | succ n =>
  rw [byteTableOkW.eq_2] at hm
  rcases c1 : callW p n "pin_at" [54] s₀.mem with _ | ⟨r₁, m₁⟩
  · rw [c1] at hm; cases hm
  rw [c1] at hm
  obtain ⟨e₁, -, H1⟩ := callW_pinAtLit p hp.pinAt n s₀.mem 54 r₁ m₁ c1
  subst e₁
  simp only [byteTableOkW.k_pin_at] at hm
  rcases c2 : callW p n "pin_at" [56] s₀.mem with _ | ⟨r₂, m₂⟩
  · rw [c2] at hm; cases hm
  rw [c2] at hm
  obtain ⟨e₂, -, hr₂⟩ := callW_pinAtLit p hp.pinAt n s₀.mem 56 r₂ m₂ c2
  subst e₂
  simp only [byteTableOkW.k_pin_at_2] at hm
  rcases c3 : callW p n "proj_table_ok" [vis, r₁.headD 0, 0, r₂.headD 0, 0, 1] s₀.mem with _ | ⟨r₃, m₃⟩
  · rw [c3] at hm; cases hm
  rw [c3] at hm
  simp only [byteTableOkW.k_proj_table_ok, Option.some.injEq, Prod.mk.injEq] at hm
  obtain ⟨hr, hm⟩ := hm
  have hcw : HW (r₂.headD 0) := by rw [hr₂]; exact hS.pins.lits_lt 4 (by decide)
  obtain ⟨s₃, hs₃, -, hm₃, hres⟩ := triple_of_callW (s₀ := ⟨s₀.mem, Locals.init []⟩)
    (projTableOk_word hp n _ vis _ 0 _ 0 1 hS.env hS.erec hcw) c3
  refine ⟨hm.symm.trans (hs₃.symm.trans hm₃), ?_⟩
  have e1 : (pinAt 54).run a₀ = .ok (decI (r₁.headD 0), a₀) := by rw [H1]; exact pinAt_runLit hS.pins 54 (by decide) (by decide)
  have e2 : (pinAt 56).run a₀ = .ok (decI (r₂.headD 0), a₀) := by
    rw [hr₂]; exact pinAt_runLit hS.pins 56 (by decide) (by decide)
  simp only [byteTableOk, pinByteArray, PIN_BYTE_ARRAY, pinByteArrayMk, PIN_BYTE_ARRAY_MK, StateT.run_bind, e1, e2, except_ok_bind]
  have hres' := hres
  simp only [UInt64.toNat_ofNat] at hres'
  rw [← hres']
  simp only [decBool, hr]
  rfl

/-- **`byte_lit_stored(vis)` is `fe.byteLitStoredBy`**: `natLitStoredBy`, then the nine names of
the byte array literal (`litsStored 3 12`). -/
@[refines ConRon.Arena.IFEnv.byteLitStoredBy]
theorem byteLitStored_ok (p : Prog) (hp : LitProjProg p) : ByteLitStoredOK p := by
  intro n s₀ vis fe hE
  refine triple_post (byteLitStored_specW p hp.byteLitStored n s₀ vis) fun r s ⟨hL, hm⟩ => ?_
  cases n with
  | zero => rw [byteLitStoredW.eq_1] at hm; cases hm
  | succ n =>
  rw [byteLitStoredW.arm1] at hm
  rcases c1 : callW p n "lits_stored" [vis, 0, 3] s₀.mem with _ | ⟨r₁, m₁⟩
  · rw [c1, byteLitStoredW.k_lits_stored.none] at hm; cases hm
  rw [c1] at hm
  obtain ⟨s₁, hs₁, -, hm₁, h₁⟩ := triple_of_callW (s₀ := ⟨s₀.mem, Locals.init []⟩)
    (litsStored_refines hp.flags n ⟨s₀.mem, Locals.init []⟩ vis 0 3 hE (by decide)) c1
  have e₁ : m₁ = s₀.mem := hs₁.symm.trans hm₁
  subst e₁
  by_cases z : r₁.headD 0 = 0
  · rw [byteLitStoredW.k_lits_stored.arm1 _ _ _ _ _ z] at hm
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨hr, hm⟩ := hm
    refine ⟨hL, hm.symm, ?_⟩
    have hn : fe.natLitStoredBy = false := by
      show fe.litsStored (UInt64.toNat 0) (UInt64.toNat 3) = false; rw [← h₁, z]; rfl
    simp only [IFEnv.byteLitStoredBy, hn, Bool.false_and, decBool, ← hr]; rfl
  rw [byteLitStoredW.k_lits_stored.arm2 _ _ _ _ _ z] at hm
  rcases c2 : callW p n "lits_stored" [vis, 3, 12] s₀.mem with _ | ⟨r₂, m₂⟩
  · rw [c2, byteLitStoredW.k_lits_stored_2.none] at hm; cases hm
  rw [c2, byteLitStoredW.k_lits_stored_2.arm1] at hm
  simp only [Option.some.injEq, Prod.mk.injEq] at hm
  obtain ⟨hr, hm⟩ := hm
  obtain ⟨s₂, hs₂, -, hm₂, h₂⟩ := triple_of_callW (s₀ := ⟨s₀.mem, Locals.init []⟩)
    (litsStored_refines hp.flags n ⟨s₀.mem, Locals.init []⟩ vis 3 12 hE (by decide)) c2
  refine ⟨hL, hm.symm.trans (hs₂.symm.trans hm₂), ?_⟩
  have hn : fe.natLitStoredBy = true := by
    show fe.litsStored (UInt64.toNat 0) (UInt64.toNat 3) = true; rw [← h₁]; simpa using z
  show (fe.natLitStoredBy && fe.litsStored (UInt64.toNat 3) (UInt64.toNat 12)) = _
  rw [hn, Bool.true_and, ← h₂, decBool, hr]

theorem litProj_ok (p : Prog) (hp : LitProjProg p) : LitProjOK p := by
  sorry

theorem strOfListExpand_ok (p : Prog) (hp : LitProjProg p) : StrOfListExpandOK p := by
  sorry

end L.Arena
