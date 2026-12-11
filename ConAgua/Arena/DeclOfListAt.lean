module

public import ConAgua.Arena.DeclOfListT
public import ConAgua.Arena.DeclOfListStmts
public import ConAgua.Arena.DeclOfListLoop
public import ConAgua.Arena.DeclNatLit
import ConAgua.Arena.DeclByteGuard
import ConAgua.Arena.DeclByteTower
import ConAgua.Arena.StrLitTy
import ConAgua.Arena.LitProjRefine
import ConAgua.Arena.DeclDivGateT1
import ConAgua.Arena.DeclDivGateT2
import ConAgua.Arena.RefWalk
import ConAgua.Arena.StageC
import ConAgua.Checker.NoVerdictTree
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import ConAgua.Census.Attr
import ConRon.Bridge.Checker.OfList
import ConRon.Bridge.Checker.Names
import ConRon.Bridge.Checker.ByteOpCore
import ConRon.Bridge.Core.Walks.StrLit
import all ConAgua.Arena.DeclArmsStr

@[expose] public section

/-!
# The `String.ofList`/`Char.ofNat` gate past the reads (lane `ronsync17`, helper `ronsync17-oflist2`)

`check_of_list_gate_at` under `StageC` (`colgAt_ref : ColgAtSpec p dn`, the contract `colg_ref`
rests on), mirroring con-ron's `checkOfListGateAt_bridge`: the environment (`of_list_env_ok`,
`char_of_nat_env_guard`), the stored value, for `String.ofList` its bytes (`of_list_bytes_eq`, one
`is_def_eq_core` at depth 1), the statements (`of_list_cert_stmts_at`) and the variant loop
(`colLoop_ref`). The UTF-8 certificates' environment guard is their gate's (`StrCertEnvGuardC`).
-/

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena
open ConRon.Bridge (CheckOK StepOK PinsDenote CoreStep)

local notation "V" => ConLeche.CheckMode.verified

/-! ## The environment -/

l_model charOfNatEnvGuard_specW (p : Prog)
    (hp : p.lookup "char_of_nat_env_guard" = some charOfNatEnvGuardL)
  fns [hp ↦ charOfNatEnvGuardW list]
  specs [callW_spec p n "nat_lit_supported", callW_spec p n "iw_alloc",
    callW_spec p n "char_of_nat_env_names", callW_spec p n "names_stored"]
  grind [arena_grind] bind ntBW

l_model ofListEnvOk_specW (p : Prog) (hp : p.lookup "of_list_env_ok" = some ofListEnvOkL)
  fns [hp ↦ ofListEnvOkW list]
  specs [callW_spec p n "pin_at", callW_spec p n "env_find", callW_spec p n "char_ty_ok",
    callW_spec p n "char_tower_ok", callW_spec p n "str_table_ok", callW_spec p n "str_cert_env_guard",
    callW_spec p n "char_of_nat_env_guard"]
  grind [arena_grind] bind ntBW

/-- The environment's program facts. -/
structure OfListEnvProg (p : Prog) : Prop extends StrCertProg p where
  nl : NatLitProg p
  sl : StrLitProg p
  bt : ByteTowerProg p
  bcl : ByteClosed p
  lp : LitProjProg p
  lCharOfNatEnvGuard : p.lookup "char_of_nat_env_guard" = some charOfNatEnvGuardL
  lOfListEnvOk : p.lookup "of_list_env_ok" = some ofListEnvOkL

section env
variable {vis : Word} {fe : IFEnv} {p : Prog}

/-- **`char_of_nat_env_guard(vis)` refines `charOfNatEnvGuard`**: the `Nat` literal's support
(`natLitSupported_ref`), then the four names into a fresh slice and their lookups
(`namesStored_call`). -/
@[refines ConRon.Arena.charOfNatEnvGuard]
theorem charOfNatEnvGuard_ref (hX : OfListEnvProg p) :
    CallRef p "char_of_nat_env_guard" [vis] (StageR vis fe) (charOfNatEnvGuard fe)
      (KeepPost vis fe decW0B) := by
  intro k m a r m' hS hc
  cases k with
  | zero => rw [callW_zero] at hc; cases hc
  | succ k =>
  have hw := callW_model (M := fun mm => charOfNatEnvGuardW p (k + 1) mm vis)
    (charOfNatEnvGuard_specW p hX.lCharOfNatEnvGuard (k + 1) · vis) hc
  simp only [charOfNatEnvGuardW] at hw
  obtain ⟨r1, m1, h1, hw⟩ := ntBW_some hw
  obtain ⟨x1, a1, hrun1, hS1, hg1, hd1⟩ := natLitSupported_ref hX.nl k m a r1 m1 hS h1
  unfold charOfNatEnvGuard
  by_cases z1 : r1.headD 0 = 0
  · rw [ite_eq_left z1] at hw
    simp only [Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hx1 : x1 = false := by rw [← hd1.1, z1]; rfl
    refine ⟨false, a1, ?_, hS1, hg1, by simp [decW0B]⟩
    simp only [StateT.run_bind, hrun1, L.Arena.except_ok_bind, hx1, Bool.not_false, ↓reduceIte]
    rfl
  rw [ite_eq_right z1] at hw
  have hx1 : x1 = true := by rw [← hd1.1]; simpa [List.headD] using z1
  obtain ⟨r2, m2, h2, hw⟩ := ntBW_some hw
  have h2' := iwAlloc_fref p hX.lIwAlloc 4 k m1 r2 m2 hS1.iw h2
  have hS2 : StageR vis fe m2 a1 := h2'.2.2.1.2 _ _ _ hS1
  obtain ⟨r3, m3, h3, hw⟩ := ntBW_some hw
  obtain ⟨r4, m4, h4, hw⟩ := ntBW_some hw
  simp only [Option.some.injEq, Prod.mk.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  -- the four names
  cases k with
  | zero => rw [callW_zero] at h3; cases h3
  | succ k =>
  have hw3 := callW_model (M := fun mm => charOfNatEnvNamesW p (k + 1) mm (r2.headD 0))
    (charOfNatEnvNames_specW p hX.lCharOfNatEnvNames (k + 1) · (r2.headD 0)) h3
  rw [charOfNatEnvNamesW.arm1] at hw3
  have hP := hS2.check.pins
  obtain ⟨r6, m6, h6, hw3⟩ := ntBW_some hw3
  obtain ⟨e6, hl6, hp6⟩ := pinAtCallS hX.lPinAt hP h6
  subst m6
  obtain ⟨r7, m7, h7, hw3⟩ := ntBW_some hw3
  obtain ⟨e7, hl7, hp7⟩ := pinAtCallS hX.lPinAt hP h7
  subst m7
  obtain ⟨r8, m8, h8, hw3⟩ := ntBW_some hw3
  obtain ⟨e8, hl8, hp8⟩ := pinAtCallS hX.lPinAt hP h8
  subst m8
  obtain ⟨r9, m9, h9, hw3⟩ := ntBW_some hw3
  obtain ⟨e9, hl9, hp9⟩ := pinAtCallS hX.lPinAt hP h9
  subst m9
  simp only [Option.some.injEq, Prod.mk.injEq] at hw3
  obtain ⟨-, e3⟩ := hw3
  have hR := recPost_alloc (ws := [r6.headD 0, r7.headD 0, r8.headD 0, r9.headD 0]) rfl hS1.iw h2'
  have e : m3 = wrIW m2 (r2.headD 0) [r6.headD 0, r7.headD 0, r8.headD 0, r9.headD 0] := by
    rw [← e3]; simp only [wrIW, UInt64.add_assoc, UInt64.reduceAdd]
  subst e
  have hS3 := hR.2.1.2 _ _ _ hS1
  have hg3 := hR.2.1.1
  have hA := WordsAt.of_post hR
  have hH := allH_cons hl6 (allH_cons hl7 (allH_cons hl8 (allH_cons hl9 allH_nil)))
  have hdec := hA.dec (κ := .name) hH 0 4 (by simp)
  simp only [Nat.add_zero, List.drop_zero, List.take_succ_cons, List.take_zero, List.map_cons,
    List.map_nil] at hdec
  obtain ⟨rfl, hr4⟩ := namesStored_call hX.toStrCertProg hS3.check.env hS3.iw.iwSize _ (r2.headD 0) 4 (k + 1) r4 m4
    (by rw [show (4 : Word).toNat = 4 from rfl]; exact hdec) h4
  have q6 : (pinAt 20).run a1 = .ok (decI (r6.headD 0), a1) := hp6
  have q7 : (pinAt 0).run a1 = .ok (decI (r7.headD 0), a1) := hp7
  have q8 : (pinAt 29).run a1 = .ok (decI (r8.headD 0), a1) := hp8
  have q9 : (pinAt 30).run a1 = .ok (decI (r9.headD 0), a1) := hp9
  refine ⟨namesStored fe [decI (r6.headD 0), decI (r7.headD 0), decI (r8.headD 0),
    decI (r9.headD 0)], a1, ?_, hS3, hg1.trans hg3, ?_⟩
  · simp only [StateT.run_bind, hrun1, L.Arena.except_ok_bind, hx1, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, charOfNatEnvNames, natBleName_eq, pinEq, PIN_EQ, boolName,
      pinBool, PIN_BOOL, boolTrueName, pinBoolTrue, PIN_BOOL_TRUE, q6, q7, q8, q9,
      StateT.run_pure]
    rfl
  · simp only [decW0B, List.headD_cons, hr4]
    split <;> rename_i h <;> simp only [h] <;> decide

/-- **The contract of `str_cert_env_guard`** (the UTF-8 certificates' environment guard,
`strCertEnvGuardC`): under `StageC`, `str_cert_env_guard(vis)` is the twin's `strCertEnvGuard`, a
core step. -/
def StrCertEnvGuardC (p : Prog) : Prop :=
  ∀ {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv} {env : ConLeche.Env} {k : Nat}
    {m m' : Mem} {a : AState} {r : List Word},
    callW p k "str_cert_env_guard" [vis] m = some (r, m') → StageC dn vis fe env m a →
    L.Stubs.CrOK m →
    ∃ x a', (strCertEnvGuard fe).run a = .ok (x, a') ∧ StageC dn vis fe env m' a' ∧
      CoreStep env fe a a' ∧ IWGrow m m' ∧ decW0B m' r x

/-- A `[b]` result decodes as `b`'s word does. -/
theorem decW0B_single {m : Mem} {r : List Word} {x : Bool} (h : decW0B m r x) :
    decW0B m [r.headD 0] x := h

/-- **`of_list_env_ok(vis, isOfList, ok2)` refines `ofListEnvOk` under `StageC`** (con-ron's
`ofListEnvOk_run`): `Char`'s type and its tower by their core refinements lifted
(`StageT.sim_ol`), `String`'s table (`strTableOk_okR`, a read), the UTF-8 certificates'
environment (`StrCertEnvGuardC`), `Char.ofNat`'s (`charOfNatEnvGuard_ref`, a leaf). -/
@[refines ConRon.Arena.ofListEnvOk]
theorem ofListEnvOkC (hX : OfListEnvProg p) (hol : OlFe2Closed p) (hsg : StrCertEnvGuardC p)
    (hcl : LeafClosed p) (hkp : CrKeep p) {dn : NIdx → Option ConLeche.Name} {env : ConLeche.Env}
    {iso ok2 : Word} {k : Nat} {m m' : Mem} {a : AState} {r : List Word}
    (hcall : callW p k "of_list_env_ok" [vis, iso, ok2] m = some (r, m'))
    (hC : StageC dn vis fe env m a) (hCr : L.Stubs.CrOK m) :
    ∃ x a', (ofListEnvOk fe (iso != 0) (ok2 != 0)).run a = .ok (x, a') ∧
      StageC dn vis fe env m' a' ∧ CoreStep env fe a a' ∧ IWGrow m m' ∧ decW0B m' r x := by
  cases k with
  | zero => rw [callW_zero] at hcall; cases hcall
  | succ k =>
  have hw := callW_model (M := fun mm => ofListEnvOkW p (k + 1) mm vis iso ok2)
    (ofListEnvOk_specW p hX.lOfListEnvOk (k + 1) · vis iso ok2) hcall
  rw [ofListEnvOkW.arm1] at hw
  have hM := hX.toMasterProg
  -- `Char`'s pin and its row
  obtain ⟨r1, m1, h1, hw1⟩ := ntBW_some hw
  clear hw hcall
  obtain ⟨e1, hl1, hp1⟩ := pinAtCallS hX.lPinAt hC.stage.check.pins h1
  subst m1
  have q1 : pinChar.run a = .ok (decI (r1.headD 0), a) := hp1
  obtain ⟨-, dch⟩ := ConRon.Bridge.pinAt_run (x := ConLeche.charName) hC.check.pins rfl hp1
  obtain ⟨r2, m2, h2, hw2⟩ := ntBW_some hw1
  obtain ⟨e2, hfd⟩ := envFind_call hM (r1.headD 0) hl1 hC.stage.check.env h2
  subst m2
  have hdec : r2.headD 0 ≠ 0 → ∃ ci, decCI (erecP m) (r2.tail.headD 0).toNat = some ci := by
    intro h0
    cases hf : fe.find? (decI (r1.headD 0)) with
    | none => rw [hf] at hfd; exact absurd hfd h0
    | some ci => rw [hf] at hfd; exact ⟨ci, hfd.2⟩
  have hfound := envFound_of_decFd hfd
  -- `Char`'s type
  obtain ⟨r3, m3, h3, hw3⟩ := ntBW_some hw2
  obtain ⟨x3, a3, hrun3, hT3, hg3, -, hx3, -⟩ := StageT.sim_ol hol (by decide) hC.stageT
    (fun _ _ _ hS h => charTyOk_call p hX.sl hS hdec h) r3 m3 h3
  rw [hfound] at hrun3
  obtain ⟨hck3, he3, hpi3, -⟩ := ConRon.Bridge.AM.of_run (P := fun t => t = a) rfl hrun3
    (ConRon.Bridge.Core.charTyOk_spec a _ _ hC.check
      (ConRon.Bridge.optCI_of_ienv hC.check.state hC.check.ienv dch))
  have c3 : CoreStep env fe a a3 := ⟨hck3, he3, hpi3⟩
  have hC3 := StageC.of_T hT3 hck3
  have hCr3 := hkp.call (im_mem _ rfl) h3 hCr
  unfold ofListEnvOk
  simp only [StateT.run_bind, q1, L.Arena.except_ok_bind, hrun3]
  by_cases z3 : r3.headD 0 = 0
  · rw [ite_eq_left z3, Option.some.injEq, Prod.mk.injEq] at hw3
    obtain ⟨rfl, rfl⟩ := hw3
    have e3 : x3 = false := by rw [← hx3, decBool, z3]; rfl
    refine ⟨false, a3, by rw [e3]; rfl, hC3, c3, hg3, by simp [decW0B]⟩
  rw [ite_eq_right z3] at hw3
  have e3 : x3 = true := by rw [← hx3, decBool]; exact bne_iff_ne.mpr z3
  simp only [e3, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  -- `Char`'s tower
  obtain ⟨r4, m4, h4, hw4⟩ := ntBW_some hw3
  obtain ⟨x4, a4, hrun4, hT4, hg4, -, hx4, -⟩ := StageT.sim_ol hol (by decide) hC3.stageT
    (fun _ _ _ hS h => charTowerOk_call hX.bt hS h) r4 m4 h4
  obtain ⟨hck4, he4, hpi4, -⟩ := ConRon.Bridge.AM.of_run (P := fun t => t = a3) rfl hrun4
    (ConRon.Bridge.Core.charTowerOk_spec a3 hck3)
  have c4 : CoreStep env fe a a4 := c3.trans ⟨hck4, he4, hpi4⟩
  have hC4 := StageC.of_T hT4 hck4
  have hCr4 := hkp.call (im_mem _ rfl) h4 hCr3
  have hg4' : IWGrow m m4 := hg3.trans hg4
  simp only [StateT.run_bind, hrun4, L.Arena.except_ok_bind]
  by_cases z4 : r4.headD 0 = 0
  · rw [ite_eq_left z4, Option.some.injEq, Prod.mk.injEq] at hw4
    obtain ⟨rfl, rfl⟩ := hw4
    have e4 : x4 = false := by rw [← hx4, decBool, z4]; rfl
    refine ⟨false, a4, by rw [e4]; rfl, hC4, c4, hg4', by simp [decW0B]⟩
  rw [ite_eq_right z4] at hw4
  have e4 : x4 = true := by rw [← hx4, decBool]; exact bne_iff_ne.mpr z4
  simp only [e4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  -- the definition's own shape
  by_cases z2 : ok2 = 0
  · rw [ite_eq_left z2, Option.some.injEq, Prod.mk.injEq] at hw4
    obtain ⟨rfl, rfl⟩ := hw4
    refine ⟨false, a4, by simp [z2]; rfl, hC4, c4, hg4', by simp [decW0B]⟩
  rw [ite_eq_right z2] at hw4
  have e2 : (ok2 != 0) = true := by simpa using z2
  simp only [e2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases zi : iso = 0
  · -- `Char.ofNat`'s environment
    rw [ite_eq_right (by simpa using zi)] at hw4
    have ei : (iso != 0) = false := by simp [zi]
    simp only [ei, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨r7, m7, h7, hw5⟩ := ntBW_some hw4
    simp only [Option.some.injEq, Prod.mk.injEq] at hw5
    obtain ⟨rfl, rfl⟩ := hw5
    obtain ⟨x7, a7, hrun7, hS7, hg7, hd7⟩ := charOfNatEnvGuard_ref hX k m4 a4 r7 m7 hC4.stage h7
    obtain ⟨c7, -⟩ := ConRon.Bridge.charOfNatEnvGuard_run hC4.check hrun7
    have hC7 := StageC.of_core hC4 hS7 (callW_leafFrame hcl (leaf_mem _ (by decide)) h7) c7
    exact ⟨x7, a7, hrun7, hC7, c4.trans c7, hg4'.trans hg7, decW0B_single hd7⟩
  -- `String`'s table and the UTF-8 certificates' environment
  rw [ite_eq_left (by simpa using zi)] at hw4
  have ei : (iso != 0) = true := by simpa using zi
  simp only [ei, ↓reduceIte]
  obtain ⟨r5, m5, h5, hw6⟩ := ntBW_some hw4
  obtain ⟨s5, hs5, -, hm5, hrun5, hle5⟩ := triple_of_callW (s₀ := ⟨m4, Locals.init []⟩)
    (strTableOk_okR p hX.lp k _ a4 vis fe (hC4.stage.check.pins.full hC4.flag) hC4.stage.check.env) h5
  have e5 : m5 = m4 := by rw [← hs5, hm5]
  subst e5
  by_cases z5 : r5.headD 0 = 0
  · rw [ite_eq_left z5, Option.some.injEq, Prod.mk.injEq] at hw6
    obtain ⟨rfl, rfl⟩ := hw6
    have e5 : decBool r5 = false := by rw [decBool, z5]; rfl
    refine ⟨false, a4, ?_, hC4, c4, hg4', by simp [decW0B]⟩
    simp only [StateT.run_bind, hrun5, L.Arena.except_ok_bind, e5, Bool.not_false, ↓reduceIte]
    rfl
  rw [ite_eq_right z5] at hw6
  have e5 : decBool r5 = true := by rw [decBool]; exact bne_iff_ne.mpr z5
  simp only [StateT.run_bind, hrun5, L.Arena.except_ok_bind, e5, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte]
  obtain ⟨r6, m6, h6, hw7⟩ := ntBW_some hw6
  simp only [Option.some.injEq, Prod.mk.injEq] at hw7
  obtain ⟨rfl, rfl⟩ := hw7
  have hCr5 := hkp.call (im_mem _ rfl) h5 hCr4
  obtain ⟨x6, a6, hrun6, hC6, c6, hg6, hd6⟩ := hsg h6 hC4 hCr5
  exact ⟨x6, a6, hrun6, hC6, c4.trans c6, hg4'.trans hg6, decW0B_single hd6⟩

end env

end L.Ind
