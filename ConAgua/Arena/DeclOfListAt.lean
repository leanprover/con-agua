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

/-! ## The gate past the reads -/

/-- **The model of `check_of_list_gate_at`, both outcomes**: the leaves through their `Option`
models, `is_def_eq_core` and the variant loop through `callE`. -/
l_model checkOfListGateAt_specE (p : Prog)
    (hf : p.lookup "check_of_list_gate_at" = some checkOfListGateAtL)
  fns [hf ↦ colgAtE]
  specs [callW_spec p n "of_list_env_ok", callW_spec p n "of_list_bytes_eq",
    callW_spec p n "of_list_cert_stmts_at"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  heartbeats 400000 unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- The gate's program facts. -/
structure ColgAtProg (p : Prog) : Prop extends OfListEnvProg p where
  stmts : OfListStmtsProg p
  loop : OfListLoopProg p
  lAt : p.lookup "check_of_list_gate_at" = some checkOfListGateAtL
  ol : OlFe2Closed p

/-- **`check_of_list_gate_at` refines `checkOfListGateAt` under `StageC`, both outcomes**
(con-ron's `checkOfListGateAt_bridge`): the environment (`ofListEnvOkC`; `false` the twin's
decline), the stored value (`g = 0`: the twin's internal error, class `0`), for `String.ofList` its
bytes (`ofListBytesEq_ref`, one `is_def_eq_core` at depth 1), the statements
(`ofListCertStmtsAt_ref`) and the variant loop (`colLoop_ref`). -/
@[refines ConRon.Arena.checkOfListGateAt]
theorem colgAt_ref {p : Prog} (hX : ColgAtProg p) (hsg : StrCertEnvGuardC p)
    (hlg : LitCertGuardC p) (hq : KnotStageProg p) (hcl : LeafClosed p) (hkp : CrKeep p)
    (hcrf : L.Ind.CrfF p) (hsA : ∀ vis fe, SubstCAll p vis fe) {dn : NIdx → Option ConLeche.Name} :
    ColgAtSpec p dn := by
  intro k hk pins pinsP vo vl vis n iso ok2 g v fe env env2 nm m a hn hvw hC henv hPI hPD hCr hnm
    hiso hgs hval hok2
  refine RefE.mono (L.Ind.RefE.ofCallE
    (checkOfListGateAt_specE p hX.lAt k ⟨m, Locals.init []⟩ vo vl vis n iso ok2 g v)
    (fun hG => hG.nv) (R := fun w _ a' => ColgAtPost dn vis fe env m w.2 a a') ?_)
    (fun w _ a' h => by obtain ⟨s', hs', -, hR⟩ := h; rw [← hs']; exact hR)
  cases k with
  | zero => rw [colgAtE.eq_1]; exact RefE.of_cls0 (by simp)
  | succ k =>
  have hk' : k ≤ 2 ^ 62 := by omega
  rw [colgAtE.arm1]
  unfold checkOfListGateAt
  -- the environment
  refine RefE.bindLift (fun _ => colgAtE.k_of_list_env_ok.none ..) fun r1 m1 h1 => ?_
  obtain ⟨x1, a1, hrun1, hC1, c1, hg1, hd1⟩ :=
    ofListEnvOkC hX.toOfListEnvProg hX.ol hsg hcl hkp h1 hC hCr
  have hCr1 := hkp.call (im_mem _ rfl) h1 hCr
  refine ⟨x1, a1, hrun1, ?_⟩
  rw [colgAtE.k_of_list_env_ok.eq_2]
  refine RefE.split (d := (!x1) = true) (fun z => by rw [← hd1.1, z]; rfl)
    (fun z => by rw [← hd1.1] at z; simpa using z) (fun _ _ => ?_) (fun z1 _ => ?_)
  · refine RefE.split (d := (iso != 0) = true) (fun z => by simpa using z) (fun z => by simpa using z)
      (fun _ _ => fun _ => ErrClaim.fail _ (.notImplemented _) rfl)
      (fun _ _ => fun _ => ErrClaim.fail _ (.notImplemented _) rfl)
  -- the stored value
  by_cases hg0 : g = 0
  · rw [ite_eq_left hg0]; exact RefE.of_cls0 rfl
  rw [ite_eq_right hg0]
  have hdo : L.Arena.decOE [g, v] = some (decE v) := by simp [L.Arena.decOE, hg0]
  obtain ⟨cv', vE, hint', hfind, hdv, hvf⟩ := hval _ hdo
  have hv : H v := hvw hg0
  rw [hdo]
  dsimp only
  have hdv1 := ConRon.Bridge.denote_ext hdv c1.ext
  have hnm1 := ConRon.Bridge.denoteN_ext hnm c1.ext
  -- the statements and the loop, from past the bytes
  have tail : ∀ {m2 : Mem} {a2 : AState}, StageC dn vis fe env m2 a2 → L.Stubs.CrOK m2 →
      IWGrow m m2 → CoreStep env fe a a2 →
      RefE (VerdictCtx p) (colgAtE.j1 p k vo vl vis n iso v m2)
        (do
          let stmts ← ofListCertStmtsAt (decI n) (decE v)
          checkOfListLoop V fe (decI n) (decE v) (iso != 0) stmts pins) a2
        (fun w _ a' => ColgAtPost dn vis fe env m w.2 a a') := by
    intro m2 a2 hC2 hCr2 hg2 c2
    rw [colgAtE.j1.eq_1]
    refine RefE.bindLift (fun _ => colgAtE.k_of_list_cert_stmts_at.none ..) fun r3 m3 h3 => ?_
    obtain ⟨ss, a3, hrun3, hS3, hg3, hd3⟩ :=
      ofListCertStmtsAt_ref hX.stmts n v k m2 a2 r3 m3 ⟨hC2.stage, hn, hv⟩ h3
    obtain ⟨c3, hsd⟩ := ConRon.Bridge.ofListCertStmtsAt_run hC2.check
      (ConRon.Bridge.denoteN_ext hnm c2.ext) (ConRon.Bridge.denote_ext hdv c2.ext) hrun3
    have hC3 := StageC.of_core hC2 hS3 (callW_leafFrame hcl (leaf_mem _ (by decide)) h3) c3
    have hCr3 := hkp.call (im_mem _ rfl) h3 hCr2
    simp only [decStmtL, L.getD_zero, L.getD_one] at hd3
    have c03 := c2.trans c3
    have hg03 : IWGrow m m3 := hg2.trans hg3
    refine ⟨ss, a3, hrun3, ?_⟩
    rw [colgAtE.k_of_list_cert_stmts_at.arm1]
    refine RefE.lastE (fun _ => colgAtE.k_check_of_list_loop.none ..)
      (f := fun rm => (0, rm.2)) (fun _ => colgAtE.k_check_of_list_loop.arm1 ..) id
      (colLoop_ref hX.loop hlg hq hcl hkp hcrf (hsA vis fe) henv n v iso (r3.headD 0)
        (r3.tail.headD 0) hn hv hvf ss pins pinsP vo vl k hk' m3 a3 hC3 hCr3 (hPI.grow hg03)
        (ConRon.Bridge.PinsDenote.mono c03.ext _ _ hPD) (ConRon.Bridge.denoteN_ext hnm c03.ext)
        (ConRon.Bridge.denote_ext hdv c03.ext) hiso hd3 hsd) fun _ _ _ _ hR => ?_
    exact ⟨hR.stage, hg03.trans hR.grow, c03.ext.trans hR.ext, by rw [hR.pins, c03.pins]⟩
  by_cases hi : iso = 0
  · -- `Char.ofNat`: no bytes
    rw [ite_eq_right (by simpa using hi)]
    have ei : (iso != 0) = false := by simp [hi]
    simp only [ei, Bool.false_eq_true, ↓reduceIte]
    refine RefE.bind_right rfl ?_
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have ht := tail hC1 hCr1 hg1 c1
    rw [ei] at ht
    exact ht
  -- `String.ofList`'s bytes
  rw [ite_eq_left (by simpa using hi)]
  have ei : (iso != 0) = true := by simpa using hi
  simp only [ei, ↓reduceIte]
  refine RefE.bindLift (fun _ => colgAtE.k_of_list_bytes_eq.none ..) fun r2 m2 h2 => ?_
  obtain ⟨⟨lhs, rhs⟩, a2, hrun2, hS2, hg2, hl2, hr2, hd2l, hd2r⟩ :=
    ofListBytesEq_ref hX.stmts v k m1 a1 r2 m2 ⟨hC1.stage, hv⟩ h2
  obtain ⟨c2, hdl, hdr⟩ := ConRon.Bridge.ofListBytesEq_run hC1.check hdv1 hrun2
  have hC2 := StageC.of_core hC1 hS2 (callW_leafFrame hcl (leaf_mem _ (by decide)) h2) c2
  have hCr2 := hkp.call (im_mem _ rfl) h2 hCr1
  have c02 := c1.trans c2
  refine ⟨(lhs, rhs), a2, hrun2, ?_⟩
  rw [colgAtE.k_of_list_bytes_eq.arm1]
  dsimp only at hd2l hd2r
  subst hd2l hd2r
  obtain ⟨hw1, hw2⟩ := ConRon.Bridge.ofListBytesEq_wscoped hvf
  refine RefE.bindCall (fun _ => colgAtE.k_is_def_eq_core.eq_1 ..)
    (fun hcE _ h3 => hcE.core.isDefEqCore k hk' hC2.stageT 1 (r2.headD 0) (r2.tail.headD 0) hl2 hr2
      _ h3)
    (fun b h3 => hq.isDefEqCore_sim k hk' hC2.stageT 1 (r2.headD 0) (r2.tail.headD 0) hl2 hr2 b.1
      b.2 h3)
    fun r3 m3 x3 a3 h3 hrun3 ⟨hT3, hg3, hd3⟩ => ?_
  have hCr3 := hkp.call (im_mem _ rfl) (callW_of_callE h3) hCr2
  obtain ⟨hck3, hx3, hp3, -⟩ := defeq_check henv hC2.check hdl hdr hw1 hw2 hrun3
  have c3 : CoreStep env fe a2 a3 := ⟨hck3, hx3, hp3⟩
  have hC3 := L.Ind.StageC.of_T hT3 hck3
  rw [colgAtE.k_is_def_eq_core.eq_2]
  refine RefE.split (d := (!x3) = true) (fun z => by rw [← hd3, decBool_false_of z]; rfl)
    (fun z => by rw [← hd3] at z; simpa [decBool] using z)
    (fun _ _ => fun _ => ErrClaim.fail _ (.notImplemented _) rfl) (fun _ _ => ?_)
  have ht := tail hC3 hCr3 ((hg1.trans hg2).trans hg3) (c02.trans c3)
  rw [ei] at ht
  exact ht

end L.Ind
