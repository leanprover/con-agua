module

public import ConAgua.Arena.LitProjSpec
public import ConAgua.Arena.LitProjData
public import ConAgua.Arena.EnvFlags
public import ConAgua.Arena.WhnfProjRefine
import ConAgua.Arena.WhnfProjRefine2
import ConAgua.Arena.RecLayout.TblDec
import ConAgua.Arena.ErecVocab
import ConAgua.Arena.WhnfDeltaRefine
import ConAgua.Arena.DefEqLeaves2
import ConAgua.Arena.DerRel
import ConAgua.Arena.ArenaRel
import ConAgua.Arena.WhnfIotaRefine
import ConAgua.Arena.WhnfCoreApp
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
  litHash : p.lookup "lit_hash" = some litHash
  limbsEq : p.lookup "limbs_eq" = some limbsEq
  litMatchBytes : p.lookup "lit_match_bytes" = some litMatchBytes
  litFindBytes : p.lookup "lit_find_bytes" = some litFindBytes
  litPushBytes : p.lookup "lit_push_bytes" = some litPushBytes
  internLitBytes : p.lookup "intern_lit_bytes" = some internLitBytes
  data : ByteDataProg p

/-! ## `intern_lit_bytes` under `CoreS` -/

/-- `intern_lit_bytes` refines `internE (.lit (.byteArrayVal b))` under `ArenaD` (`internLit_D`'s
byte array form). -/
theorem internLitBytes_D (m : Mem) (a : AState) (hA : ArenaD m a) (o l r : Word)
    (hq : SliceOK m o l) (b : ByteArray) (hk : sliceL (vpool m) o.toNat l.toNat = bytesWords b)
    (hq0 : m.flag = 0 → o.toNat < 2 ^ 40) (m' : Mem) (hI : internWBytes m o l = some (r, m')) :
    AM.ok (internE (.lit (.byteArrayVal b))) a ∧
    ArenaD m' (AM.st (internE (.lit (.byteArrayVal b))) a) ∧
    AM.res (internE (.lit (.byteArrayVal b))) a = decE r := by
  obtain ⟨hR, hD⟩ := hA
  obtain ⟨hok, hX, hres⟩ := internBytes_correct m a hR.lit o l hq b hk hq0 _ _ hI
  have hfr := consInternM_frame litBytesCS_wf hI
  have hcs := AM.proto_cases litLens _ _ _ _ _ _ _ a (internE_lit_run _ a) hok
  have hR₁ := hR.lift_lit _ _ _ _ hX hfr
    (AM.st_proto litLens _ _ _ _ _ _ _ a (internE_lit_run _ a) hok)
  have hD₁ : DerR m' a :=
    DerR.frameM _ _ m m' hfr (by simp [tier1, ConsSch.wset, litBytesCS, litCSk, REC, SLOT]) a hD
  refine ⟨hok, ⟨hR₁, ?_⟩, hres⟩
  rcases hcs with h | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ <;> rw [h]
  · exact hD₁
  · exact ⟨hD₁.bvar, hD₁.fvar, hD₁.sort, hD₁.const,
      ⟨derT_push hD₁.lit.1 _ _ _ ⟨bvar_derLit _ _, fvar_derLit _ _, lp_derLit _ _⟩, hD₁.lit.2⟩, hD₁.app,
      hD₁.lam, hD₁.forallE, hD₁.letE, hD₁.proj⟩
  · exact ⟨hD₁.bvar, hD₁.fvar, hD₁.sort, hD₁.const,
      ⟨hD₁.lit.1, derT_push hD₁.lit.2 _ _ _ ⟨bvar_derLit _ _, fvar_derLit _ _, lp_derLit _ _⟩⟩, hD₁.app,
      hD₁.lam, hD₁.forallE, hD₁.letE, hD₁.proj⟩

/-- **`intern_lit_bytes` keeps `CoreS`**: it refines `internE (.lit (.byteArrayVal b))` on a slice
holding `b`'s bytes. -/
theorem internLitBytes_core {p : Prog} (hp : LitProjProg p) (n : Nat) (s₀ : St) (a₀ : AState)
    (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv) (M : ModeMaps) (eb o l : Word)
    (b : ByteArray) (hS : CoreS dn s₀.mem a₀ vis fe M eb) (hq : SliceOK s₀.mem o l)
    (hk : sliceL (vpool s₀.mem) o.toNat l.toNat = bytesWords b)
    (hq0 : s₀.mem.flag = 0 → o.toNat < 2 ^ 40) :
    CoreSpec p n "intern_lit_bytes" [o, l] (internE (.lit (.byteArrayVal b))) decH s₀ a₀ dn vis fe
      M eb := by
  have hps := hS.arena.base.lit.1.cap
  have htop := hS.arena.base.lit.1.top
  have hq1 := hq.le
  have hspec := internLitBytes_spec p hp.litHash hp.limbsEq hp.litMatchBytes hp.litFindBytes
    hp.litPushBytes hp.internLitBytes n s₀ o l (by omega) (by omega)
  apply L.M.triple_of_run
  intro s r s' hs hrun
  obtain ⟨hloc, hI⟩ := L.M.of_run (P := fun s => s = s₀) hs hrun hspec
  subst hs
  obtain ⟨hok, hD, hres⟩ := internLitBytes_D s.mem a₀ hS.arena o l _ hq b hk hq0 _ hI
  have hfr := consInternM_frame litBytesCS_wf hI
  simp only [litBytesCS, litCSk] at hfr
  have hcpl : cplL (AM.st (internE (.lit (.byteArrayVal b))) a₀) = cplL a₀ := by
    have := AM.run_of_ok _ _ hok
    exact (keeps_cplL_internNodeE _).run (by simpa only [internE] using this)
  refine ⟨hloc, hok, ⟨M, hS.arenaFrame hD hcpl hfr (by decide) (by decide) (by decide)
    (by simp) (by simp) (hmode := hS.mode.frame hfr (by simp) (by simp)), KeptAll.refl _ _,
    StackKept.of_frame hfr⟩, hres, consInternM_lt litBytesCS_wf (litR_bytes.mp hS.arena.base.lit.2) hI⟩

/-- **`lit_proj` is its model** (generated). -/
l_model litProj_specW (p : Prog) (hp : p.lookup "lit_proj" = some litProjL)
  fns [hp ↦ litProjW tuple]
  specs [callW_spec p n "pin_at", callW_spec p n "str_table_ok", callW_spec p n "intern_lit_bytes",
    callW_spec p n "byte_lit_stored", callW_spec p n "byte_table_ok", callW_spec p n "byte_lit_data"]
  grind [arena_grind] fold [tierW, idxW]
  extra [evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]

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
    (vis t i ctor np nf : Word) (hE : EnvR s₀.mem vis fe) (hc : HW ctor) :
    ⦃fun s => s = s₀⦄ invoke p (exec p n) "proj_table_ok" [vis, t, i, ctor, np, nf]
    ⦃fun r s' => LocEq s' s₀ ∧ s'.mem = s₀.mem ∧
      decBool r = projTableOk fe (decI t) i.toNat (decI ctor) np.toNat nf.toNat ∧
      (r.headD 0).toNat ≤ 1; ⊤⦄ := by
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
  obtain ⟨hm₁, -, hfx, hfound⟩ := findProj_word p hp.projp n ⟨s₀.mem, Locals.init []⟩ vis t i hE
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
    refine ⟨hm.symm, ?_, by rw [← hr]; decide⟩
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
  all_goals refine ⟨hmm.symm, ?_, by rw [← hr]; decide⟩
  all_goals unfold decBool
  all_goals rw [← hr]
  all_goals grind

/-- **`str_table_ok(vis)` is `strTableOk`**, a read. -/
@[refines ConRon.Arena.strTableOk]
theorem strTableOk_okR (p : Prog) (hp : LitProjProg p) (n : Nat) (s₀ : St) (a₀ : AState) (vis : Word)
    (fe : IFEnv) (hP : PinsFull s₀.mem a₀.pins) (hE : EnvR s₀.mem vis fe) :
    ⦃fun s => s = s₀⦄ invoke p (exec p n) "str_table_ok" [vis]
    ⦃fun r s' => LocEq s' s₀ ∧ s'.mem = s₀.mem ∧ (strTableOk fe).run a₀ = .ok (decBool r, a₀) ∧
      (r.headD 0).toNat ≤ 1; ⊤⦄ := by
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
  have hcw : HW (r₂.headD 0) := by rw [hr₂]; exact hP.lits_lt 0 (by decide)
  obtain ⟨s₃, hs₃, -, hm₃, hres, hbd⟩ := triple_of_callW (s₀ := ⟨s₀.mem, Locals.init []⟩)
    (projTableOk_word hp n _ vis _ 1 _ 0 2 hE hcw) c3
  refine ⟨hm.symm.trans (hs₃.symm.trans hm₃), ?_, by rw [← hr]; exact hbd⟩
  have e1 : (pinAt 5).run a₀ = .ok (decI (r₁.headD 0), a₀) := by rw [H1]; exact pinAt_run hP 5 (by decide)
  have e2 : (pinAt 52).run a₀ = .ok (decI (r₂.headD 0), a₀) := by
    rw [hr₂]; exact pinAt_runLit hP 52 (by decide) (by decide)
  simp only [strTableOk, pinString, PIN_STRING, pinStringOfByteArray, PIN_STRING_OF_BYTE_ARRAY, StateT.run_bind, e1, e2, except_ok_bind]
  have hres' := hres
  simp only [UInt64.toNat_ofNat] at hres'
  rw [← hres']
  simp only [decBool, hr]
  rfl


theorem strTableOk_ok (p : Prog) (hp : LitProjProg p) : StrTableOkOK p :=
  fun n s₀ a₀ _ vis fe _ _ hS => strTableOk_okR p hp n s₀ a₀ vis fe hS.pins hS.env

/-- **`byte_table_ok(vis)` is `byteTableOk`**, a read. -/
@[refines ConRon.Arena.byteTableOk]
theorem byteTableOk_okR (p : Prog) (hp : LitProjProg p) (n : Nat) (s₀ : St) (a₀ : AState) (vis : Word)
    (fe : IFEnv) (hP : PinsFull s₀.mem a₀.pins) (hE : EnvR s₀.mem vis fe) :
    ⦃fun s => s = s₀⦄ invoke p (exec p n) "byte_table_ok" [vis]
    ⦃fun r s' => LocEq s' s₀ ∧ s'.mem = s₀.mem ∧ (byteTableOk fe).run a₀ = .ok (decBool r, a₀) ∧
      (r.headD 0).toNat ≤ 1; ⊤⦄ := by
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
  have hcw : HW (r₂.headD 0) := by rw [hr₂]; exact hP.lits_lt 4 (by decide)
  obtain ⟨s₃, hs₃, -, hm₃, hres, hbd⟩ := triple_of_callW (s₀ := ⟨s₀.mem, Locals.init []⟩)
    (projTableOk_word hp n _ vis _ 0 _ 0 1 hE hcw) c3
  refine ⟨hm.symm.trans (hs₃.symm.trans hm₃), ?_, by rw [← hr]; exact hbd⟩
  have e1 : (pinAt 54).run a₀ = .ok (decI (r₁.headD 0), a₀) := by rw [H1]; exact pinAt_runLit hP 54 (by decide) (by decide)
  have e2 : (pinAt 56).run a₀ = .ok (decI (r₂.headD 0), a₀) := by
    rw [hr₂]; exact pinAt_runLit hP 56 (by decide) (by decide)
  simp only [byteTableOk, pinByteArray, PIN_BYTE_ARRAY, pinByteArrayMk, PIN_BYTE_ARRAY_MK, StateT.run_bind, e1, e2, except_ok_bind]
  have hres' := hres
  simp only [UInt64.toNat_ofNat] at hres'
  rw [← hres']
  simp only [decBool, hr]
  rfl


theorem byteTableOk_ok (p : Prog) (hp : LitProjProg p) : ByteTableOkOK p :=
  fun n s₀ a₀ _ vis fe _ _ hS => byteTableOk_okR p hp n s₀ a₀ vis fe hS.pins hS.env

/-- **`byte_lit_stored(vis)` is `fe.byteLitStoredBy`**: `natLitStoredBy`, then the nine names of
the byte array literal (`litsStored 3 12`). -/
@[refines ConRon.Arena.IFEnv.byteLitStoredBy]
theorem byteLitStored_ok' {p : Prog} (hf : EnvFlagsProg p)
    (hb : p.lookup "byte_lit_stored" = some byteLitStoredL) : ByteLitStoredOK p := by
  intro n s₀ vis fe hE
  refine triple_post (byteLitStored_specW p hb n s₀ vis) fun r s ⟨hL, hm⟩ => ?_
  cases n with
  | zero => rw [byteLitStoredW.eq_1] at hm; cases hm
  | succ n =>
  rw [byteLitStoredW.arm1] at hm
  rcases c1 : callW p n "lits_stored" [vis, 0, 3] s₀.mem with _ | ⟨r₁, m₁⟩
  · rw [c1, byteLitStoredW.k_lits_stored.none] at hm; cases hm
  rw [c1] at hm
  obtain ⟨s₁, hs₁, -, hm₁, h₁⟩ := triple_of_callW (s₀ := ⟨s₀.mem, Locals.init []⟩)
    (litsStored_refines hf n ⟨s₀.mem, Locals.init []⟩ vis 0 3 hE (by decide)) c1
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
    (litsStored_refines hf n ⟨s₀.mem, Locals.init []⟩ vis 3 12 hE (by decide)) c2
  refine ⟨hL, hm.symm.trans (hs₂.symm.trans hm₂), ?_⟩
  have hn : fe.natLitStoredBy = true := by
    show fe.litsStored (UInt64.toNat 0) (UInt64.toNat 3) = true; rw [← h₁]; simpa using z
  show (fe.natLitStoredBy && fe.litsStored (UInt64.toNat 3) (UInt64.toNat 12)) = _
  rw [hn, Bool.true_and, ← h₂, decBool, hr]

/-! ## `lit_proj` -/


theorem byteLitStored_ok (p : Prog) (hp : LitProjProg p) : ByteLitStoredOK p :=
  byteLitStored_ok' hp.flags hp.byteLitStored

/-- A `lit` node past the view checks: `view` and `viewLit` agree on its literal. -/
theorem lit_views (m : Mem) (a : AState) (hR : ArenaR m a) (h : Word) (hh : h.toNat < 2 ^ 32)
    (hv : viewOK m h LIT) (hg : tagW h = 8) :
    ∃ l, a.store.viewLit (decE h) = some l ∧ a.store.view (decE h) = some (.lit l) ∧
      RecRel m (tierW h) (idxW h) ⟨l⟩ := by
  obtain ⟨l, hl, hrel⟩ := viewLit_ok m a hR h hh hv
  obtain ⟨k, hk, hkr⟩ := node_of m a h litCS RecRel (·.lits) _ hR.lit.2 hv.2
  have hview : a.store.view (decE h) = some (.lit k.l) := by
    rw [view_tier m a hR h hh hv.1, get_lit _ h hh hg, Tbl.node?, hk]; rfl
  have hl' : a.store.viewLit (decE h) = some k.l := by
    simp only [EStore.viewLit, EStore.persGetLit]
    rw [proj_tier m a hR h hh (fun t i => t.getLit i) hv.1]
    simp only [ETables.getLit, Tbl.node?, decE_idx h (narrow_of_cnt m h hR.lit.2 rfl hv.2)]
    rw [hk]; rfl
  rw [hl] at hl'
  cases hl'
  exact ⟨_, hl, hview, hrel⟩

/-- `litProj?`'s string-literal arm. -/
def litProjStrT (fe : IFEnv) (sn : NIdx) (i : Nat) (s : String) : AM (Option EIdx) := do
  let stn ← pinString
  if sn == stn && i == 0 && fe.strLit then
    if (← strTableOk fe) then
      let x ← internE (.lit (.byteArrayVal s.toUTF8))
      pure (some x)
    else pure none
  else pure none

/-- `litProj?`'s byte-array-literal arm. -/
def litProjByteT (fe : IFEnv) (sn : NIdx) (i : Nat) (b : ByteArray) : AM (Option EIdx) := do
  let ban ← pinByteArray
  if sn == ban && i == 0 && fe.byteLitStoredBy then
    if (← byteTableOk fe) then
      let x ← byteLitData b
      pure (some x)
    else pure none
  else pure none

theorem litProj_run_notlit (fe : IFEnv) (sn : NIdx) (i : Nat) (c : EIdx) (a : AState)
    (h : c.tag ≠ ETag.lit) : (litProj? fe sn i c).run a = .ok (none, a) := by
  simp only [litProj?, beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, ↓reduceIte]; rfl

theorem litProj_run_lit (fe : IFEnv) (sn : NIdx) (i : Nat) (c : EIdx) (a : AState)
    (h : c.tag = ETag.lit) (l : ConLeche.Literal) (hl : a.store.viewLit c = some l) :
    (litProj? fe sn i c).run a = (match l with
      | .strVal s => litProjStrT fe sn i s
      | .byteArrayVal b => litProjByteT fe sn i b
      | .natVal _ => pure none).run a := by
  simp only [litProj?, h, beq_self_eq_true, ↓reduceIte, StateT.run_bind, viewLit, StateT.run_get,
    hl, pure_bind]
  cases l <;> rfl

/-- **`lit_proj(vis, sn, i, c)` refines `litProj?`**: a string literal's byte array literal interned
on its own slice (`internLitBytes_core`), a byte array literal's `byteLitData`. -/
@[refines ConRon.Arena.litProj?]
theorem litProj_ok (p : Prog) (hp : LitProjProg p) : LitProjOK p := by
  intro n s₀ a₀ dn vis fe M eb sn i c hS hsn hc
  apply L.M.triple_of_run
  intro s r s' hs0 hrun
  obtain ⟨hloc, hW⟩ := L.M.of_run (P := fun s => s = s₀) hs0 hrun
    (litProj_specW p hp.litProj n s₀ vis sn i c)
  subst hs0
  refine ⟨hloc, ?_⟩
  have hR := hS.arena.base
  cases n with
  | zero => rw [litProjW.eq_1] at hW; cases hW
  | succ n =>
  rw [litProjW.eq_2] at hW
  have hnone : (r.headD 0 = 0 ∧ r.tail.headD 0 = 0 ∧ s'.mem = s.mem) →
      (litProj? fe (decI sn) i.toNat (decE c)).run a₀ = .ok (none, a₀) →
      CoreRef (litProj? fe (decI sn) i.toNat (decE c)) a₀ decOptR dn s.mem vis fe M eb r s'.mem
        ResW := by
    intro ⟨h0, h1, hm⟩ hrun
    refine CoreRef.of_pure hS hrun hm ?_ ?_
    · simp only [decOptR, h0, decOpt_zero]
    · unfold ResW HW; rw [h0, h1]; decide
  by_cases g8 : tagW c = 8
  case neg =>
    simp only [g8, ne_eq, not_false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hW
    exact hnone ⟨hW.1.symm, hW.2.1.symm, hW.2.2.symm⟩
      (litProj_run_notlit _ _ _ _ _ (fun h => g8 ((decE_tag_lit (e := c) (hh := hc)).mp h)))
  simp only [g8, ne_eq, not_true_eq_false, ↓reduceIte] at hW
  by_cases v1 : tierW c ≠ 0 ∧ rdW (s.mem.arr64 CTL) 1 = 0
  · simp only [v1] at hW; cases hW
  simp only [v1, ↓reduceIte] at hW
  by_cases v2 : tcnt s.mem LIT (tierW c) ≤ idxW c
  · simp only [v2, ↓reduceIte] at hW; cases hW
  simp only [v2, ↓reduceIte] at hW
  obtain ⟨l, hl, hlv, hrel⟩ := lit_views s.mem a₀ hR c hc ⟨v1, UInt64.not_le.mp v2⟩ g8
  have hrunL := litProj_run_lit fe (decI sn) i.toNat (decE c) a₀
    ((decE_tag_lit (e := c) (hh := hc)).mpr g8) l hl
  cases l with
  | natVal N =>
    have hk : tfld s.mem LIT (tierW c) (idxW c) 0 = 0 := hrel.1
    simp only [hk, show (0 : Word) ≠ 1 by decide, show (0 : Word) ≠ 2 by decide, ↓reduceIte,
      Option.some.injEq, Prod.mk.injEq] at hW
    exact hnone ⟨hW.1.symm, hW.2.1.symm, hW.2.2.symm⟩ hrunL
  | strVal str =>
    have hrec : StrRec s.mem (tierW c) (idxW c) str := hrel
    simp only [hrec.1, ↓reduceIte] at hW
    rcases c1 : callW p n "pin_at" [5] s.mem with _ | ⟨r₁, m₁⟩
    · rw [c1] at hW; cases hW
    rw [c1] at hW
    obtain ⟨e₁, -, -, H1⟩ := callW_pinAt p hp.pinAt n s.mem 5 r₁ m₁ c1
    subst e₁
    simp only [litProjW.k_pin_at] at hW
    have hpw : HW (r₁.headD 0) := by rw [H1]; exact hS.pins.names_lt 5 (by decide)
    have hpin : pinString.run a₀ = .ok (decI (r₁.headD 0), a₀) := by
      rw [H1]; exact pinAt_run hS.pins 5 (by decide)
    have hcond : ((decI sn : NIdx) == decI (r₁.headD 0) && i.toNat == 0 && fe.strLit) =
        decide (sn = r₁.headD 0 ∧ i = 0 ∧ rdW (s.mem.arr64 CTL) 161 ≠ 0) := by
      rw [decI_beq _ _ hsn hpw, hS.env.strLit]
      have hi : (i.toNat == 0) = decide (i = 0) := by
        by_cases h2 : i = 0
        · subst h2; rfl
        · have : i.toNat ≠ 0 := fun e => h2 (UInt64.toNat_inj.mp (by simpa using e))
          simp [this, h2]
      rw [hi]
      by_cases h1 : sn = r₁.headD 0 <;> by_cases h2 : i = 0 <;>
        by_cases h3 : rdW (s.mem.arr64 CTL) 161 = 0 <;> simp [h1, h2, h3]
    by_cases gc : sn = r₁.headD 0 ∧ i = 0 ∧ rdW (s.mem.arr64 CTL) 161 ≠ 0
    case neg =>
      simp only [eq_false gc, ↓reduceIte, litProjW.j1, Option.some.injEq, Prod.mk.injEq] at hW
      refine hnone ⟨hW.1.symm, hW.2.1.symm, hW.2.2.symm⟩ (hrunL.trans ?_)
      simp only [litProjStrT, StateT.run_bind, hpin, except_ok_bind, hcond, decide_eq_false gc,
        Bool.false_eq_true, ↓reduceIte]; rfl
    simp only [eq_true gc, ↓reduceIte] at hW
    rcases c2 : callW p n "str_table_ok" [vis] s.mem with _ | ⟨r₂, m₂⟩
    · rw [c2] at hW; cases hW
    rw [c2] at hW
    obtain ⟨s₂, hs₂, -, hm₂, hst, -⟩ := triple_of_callW (s₀ := ⟨s.mem, Locals.init []⟩)
      (strTableOk_ok p hp n _ a₀ dn vis fe M eb hS) c2
    have e₂ : m₂ = s.mem := hs₂.symm.trans hm₂
    subst e₂
    simp only [litProjW.k_str_table_ok] at hW
    have hpre : (litProj? fe (decI sn) i.toNat (decE c)).run a₀ =
        (do if decBool r₂ then
              let x ← internE (.lit (.byteArrayVal str.toUTF8))
              pure (some x)
            else pure none : AM (Option EIdx)).run a₀ := by
      rw [hrunL]
      simp only [litProjStrT, StateT.run_bind, hpin, except_ok_bind, hcond, decide_eq_true gc,
        ↓reduceIte, hst]
    by_cases gt : r₂.headD 0 ≠ 0
    case neg =>
      simp only [eq_false gt, ↓reduceIte, litProjW.j1, Option.some.injEq, Prod.mk.injEq] at hW
      refine hnone ⟨hW.1.symm, hW.2.1.symm, hW.2.2.symm⟩ (hpre.trans ?_)
      have : decBool r₂ = false := by unfold decBool; simpa using gt
      simp only [this, Bool.false_eq_true, ↓reduceIte]; rfl
    simp only [eq_true gt, ↓reduceIte] at hW
    rcases c3 : callW p n "intern_lit_bytes" [tfld s.mem LIT (tierW c) (idxW c) 1,
      tfld s.mem LIT (tierW c) (idxW c) 2] s.mem with _ | ⟨r₃, m₃⟩
    · rw [c3] at hW; cases hW
    rw [c3] at hW
    simp only [litProjW.k_intern_lit_bytes, Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨h0, h1, hm⟩ := hW
    have hk : sliceL (vpool s.mem) (tfld s.mem LIT (tierW c) (idxW c) 1).toNat
        (tfld s.mem LIT (tierW c) (idxW c) 2).toNat = bytesWords str.toUTF8 := hrec.bytes
    have h3 := CoreSpec.of_callW (internLitBytes_core hp n ⟨s.mem, Locals.init []⟩ a₀ dn vis fe M eb _ _
      str.toUTF8 hS hrec.2.1.1 hk (hrec.2.1.flag0 hS.mode)) c3
    have hrun3 := AM.run_of_ok _ _ h3.run
    rw [h3.res] at hrun3
    have hb : decBool r₂ = true := by unfold decBool; exact bne_iff_ne.mpr gt
    refine CoreRef.of_run (v := some (decE (r₃.headD 0))) (hpre.trans ?_) (hm ▸ h3.after) ?_ ?_
    · simp only [hb, ↓reduceIte, StateT.run_bind, hrun3, except_ok_bind]; rfl
    · simp only [decOptR, ← h0, ← h1]; rfl
    · unfold ResW; rw [← h0, ← h1]; exact ⟨by unfold HW; decide, h3.resOk⟩
  | byteArrayVal b =>
    have hrec : ByteRec s.mem (tierW c) (idxW c) b := hrel
    simp only [hrec.1, show (2 : Word) ≠ 1 by decide, ↓reduceIte] at hW
    rcases c1 : callW p n "pin_at" [54] s.mem with _ | ⟨r₁, m₁⟩
    · rw [c1] at hW; cases hW
    rw [c1] at hW
    obtain ⟨e₁, -, H1⟩ := callW_pinAtLit p hp.pinAt n s.mem 54 r₁ m₁ c1
    subst e₁
    simp only [litProjW.k_pin_at_2] at hW
    have hpw : HW (r₁.headD 0) := by rw [H1]; exact hS.pins.lits_lt 2 (by decide)
    have hpin : pinByteArray.run a₀ = .ok (decI (r₁.headD 0), a₀) := by
      rw [H1]; exact pinAt_runLit hS.pins 54 (by decide) (by decide)
    have hi : (i.toNat == 0) = decide (i = 0) := by
      by_cases h2 : i = 0
      · subst h2; rfl
      · have : i.toNat ≠ 0 := fun e => h2 (UInt64.toNat_inj.mp (by simpa using e))
        simp [this, h2]
    have hcond : ((decI sn : NIdx) == decI (r₁.headD 0) && i.toNat == 0) =
        decide (sn = r₁.headD 0 ∧ i = 0) := by
      rw [decI_beq _ _ hsn hpw, hi]
      by_cases h1 : sn = r₁.headD 0 <;> by_cases h2 : i = 0 <;> simp [h1, h2]
    have hpre0 : (litProj? fe (decI sn) i.toNat (decE c)).run a₀ =
        (if ((decI sn : NIdx) == decI (r₁.headD 0) && i.toNat == 0) && fe.byteLitStoredBy then do
            if (← byteTableOk fe) then
              let x ← byteLitData b
              pure (some x)
            else pure none
          else pure none : AM (Option EIdx)).run a₀ := by
      rw [hrunL]
      simp only [litProjByteT, StateT.run_bind, hpin, except_ok_bind]
    by_cases gc : sn = r₁.headD 0 ∧ i = 0
    case neg =>
      simp only [eq_false gc, ↓reduceIte, litProjW.j1, Option.some.injEq, Prod.mk.injEq] at hW
      refine hnone ⟨hW.1.symm, hW.2.1.symm, hW.2.2.symm⟩ (hpre0.trans ?_)
      simp only [hcond, decide_eq_false gc, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
    simp only [eq_true gc, ↓reduceIte] at hW
    rcases c2 : callW p n "byte_lit_stored" [vis] s.mem with _ | ⟨r₂, m₂⟩
    · rw [c2] at hW; cases hW
    rw [c2] at hW
    obtain ⟨s₂, hs₂, -, hm₂, hst⟩ := triple_of_callW (s₀ := ⟨s.mem, Locals.init []⟩)
      (byteLitStored_ok p hp n _ vis fe hS.env) c2
    have e₂ : m₂ = s.mem := hs₂.symm.trans hm₂
    subst e₂
    simp only [litProjW.k_byte_lit_stored] at hW
    by_cases g2 : r₂.headD 0 ≠ 0
    case neg =>
      simp only [eq_false g2, ↓reduceIte, litProjW.j1, Option.some.injEq, Prod.mk.injEq] at hW
      refine hnone ⟨hW.1.symm, hW.2.1.symm, hW.2.2.symm⟩ (hpre0.trans ?_)
      have : fe.byteLitStoredBy = false := by rw [hst]; unfold decBool; simpa using g2
      simp only [this, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rfl
    simp only [eq_true g2, ↓reduceIte] at hW
    have hbs : fe.byteLitStoredBy = true := by rw [hst]; unfold decBool; exact bne_iff_ne.mpr g2
    rcases c3 : callW p n "byte_table_ok" [vis] s.mem with _ | ⟨r₃, m₃⟩
    · rw [c3] at hW; cases hW
    rw [c3] at hW
    obtain ⟨s₃, hs₃, -, hm₃, htb, -⟩ := triple_of_callW (s₀ := ⟨s.mem, Locals.init []⟩)
      (byteTableOk_ok p hp n _ a₀ dn vis fe M eb hS) c3
    have e₃ : m₃ = s.mem := hs₃.symm.trans hm₃
    subst e₃
    simp only [litProjW.k_byte_table_ok] at hW
    have hpre : (litProj? fe (decI sn) i.toNat (decE c)).run a₀ =
        (do if decBool r₃ then
              let x ← byteLitData b
              pure (some x)
            else pure none : AM (Option EIdx)).run a₀ := by
      rw [hpre0]
      simp only [hcond, decide_eq_true gc, hbs, Bool.and_self, ↓reduceIte, StateT.run_bind, htb,
        except_ok_bind]
    by_cases g3 : r₃.headD 0 ≠ 0
    case neg =>
      simp only [eq_false g3, ↓reduceIte, litProjW.j1, Option.some.injEq, Prod.mk.injEq] at hW
      refine hnone ⟨hW.1.symm, hW.2.1.symm, hW.2.2.symm⟩ (hpre.trans ?_)
      have : decBool r₃ = false := by unfold decBool; simpa using g3
      simp only [this, Bool.false_eq_true, ↓reduceIte]; rfl
    simp only [eq_true g3, ↓reduceIte] at hW
    rcases c4 : callW p n "byte_lit_data" [c] s.mem with _ | ⟨r₄, m₄⟩
    · rw [c4] at hW; cases hW
    rw [c4] at hW
    simp only [litProjW.k_intern_lit_bytes, Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨h0, h1, hm⟩ := hW
    have h4 := CoreSpec.of_callW (byteLitData_ok p hp.data n ⟨s.mem, Locals.init []⟩ a₀ dn vis fe M eb c b
      hS hc hlv) c4
    have hrun4 := AM.run_of_ok _ _ h4.run
    rw [h4.res] at hrun4
    have hb : decBool r₃ = true := by unfold decBool; exact bne_iff_ne.mpr g3
    refine CoreRef.of_run (v := some (decE (r₄.headD 0))) (hpre.trans ?_) (hm ▸ h4.after) ?_ ?_
    · simp only [hb, ↓reduceIte, StateT.run_bind, hrun4, except_ok_bind]; rfl
    · simp only [decOptR, ← h0, ← h1]; rfl
    · unfold ResW; rw [← h0, ← h1]; exact ⟨by unfold HW; decide, h4.resOk⟩

theorem strOfListExpand_ok (p : Prog) (hp : LitProjProg p) : StrOfListExpandOK p := by
  sorry

end L.Arena
