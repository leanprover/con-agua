module

public import ConAgua.Arena.DeclStrCertT
public import ConAgua.Arena.DeclByteGuard
import ConAgua.Arena.DeclDivGateT1
import ConAgua.Arena.DeclNatGate
import ConAgua.Arena.DeclDivModSpec.DivModTypePins
import ConAgua.Arena.DeclDivModSpec.DmCgW
import ConAgua.Arena.RecCheckSpec.ErToIwWStage
import ConAgua.Arena.IlpRd
import ConAgua.Arena.IndInstallSpec.DomsW
import ConAgua.Arena.IndRealMemoCrT
import ConAgua.Arena.IndRealWalkT
import ConAgua.Arena.RefWalk
import ConAgua.Arena.StageC
import ConAgua.Arena.WhnfIotaRefine
import ConAgua.Checker.NoVerdictTree
import ConAgua.L.WordOff
public import ConRon.Bridge.Checker.StrCert
import all ConRon.Bridge.Checker.StrCert

@[expose] public section

/-!
# The UTF-8 certificates' gate under `StageC` (lane `ronsync17`, helper `ronsync17-str3`)

The checks of `check_str_cert_pin` beyond the statements and the environment readers
(`DeclStrStmts.lean`, `DeclStrCertT.lean`), each refining its twin under `StageC`: the
certificates' environment (`strCertEnvGuardC`, over `byte_lit_supported`: `blsC`), one
certificate's guards (`litCertGuardC`), a variant's guards (`strPinGuardGoC`, `strPinGuardC`),
one variant's attempt (`cs_ref`, `csa_ref`), the variant loop (`csl_ref`) and the gate
(`cscp_ref : CscpSpec p dn`), mirroring the `Nat.div` family's (`DeclDivGateT1.lean`,
`DeclDivGateT2.lean`, `Verdict/DivModPinE.lean`) and con-ron's `Bridge/Checker/StrCert.lean`.
-/

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena
open L.Rom (PinSetsR PinSetR)
open ConRon.Bridge (CheckOK StepOK PinsDenote PinSetDenote CoreStep)

local notation "V" => ConLeche.CheckMode.verified

/-! ## `char_of_nat_env_names` -/

section names
variable {p : Prog}

/-- **`char_of_nat_env_names(q)` refines `charOfNatEnvNames`**: the four pinned names
(`Nat.ble`, `Eq`, `Bool`, `Bool.true`) written at `IW[q ‥ q + 3]`, the twin's state unchanged. -/
@[refines ConRon.Arena.charOfNatEnvNames]
theorem charOfNatEnvNames_call (hX : StrCertProg p) {a : AState} {q : Word} {k : Nat}
    {m m' : Mem} {r : List Word} (hP : PinsR m a.pins)
    (h : callW p k "char_of_nat_env_names" [q] m = some (r, m')) :
    ∃ ws : List Word, charOfNatEnvNames.run a = .ok (ws.map decI, a) ∧ (∀ w ∈ ws, H w) ∧
      ws.length = 4 ∧ m' = wrIW m q ws := by
  have hpa := hX.lPinAt
  cases k with
  | zero => rw [callW_zero] at h; cases h
  | succ k =>
  have hw := callW_model (M := fun mm => charOfNatEnvNamesW p (k + 1) mm q)
    (charOfNatEnvNames_specW p hX.lCharOfNatEnvNames (k + 1) · q) h
  rw [charOfNatEnvNamesW.arm1] at hw
  obtain ⟨r1, m1, h1, hw⟩ := ntBW_some hw
  obtain ⟨e1, hl1, hp1⟩ := pinAtCallS hpa hP h1
  subst m1
  obtain ⟨r2, m2, h2, hw⟩ := ntBW_some hw
  obtain ⟨e2, hl2, hp2⟩ := pinAtCallS hpa hP h2
  subst m2
  obtain ⟨r3, m3, h3, hw⟩ := ntBW_some hw
  obtain ⟨e3, hl3, hp3⟩ := pinAtCallS hpa hP h3
  subst m3
  obtain ⟨r4, m4, h4, hw⟩ := ntBW_some hw
  obtain ⟨e4, hl4, hp4⟩ := pinAtCallS hpa hP h4
  subst m4
  simp only [Option.some.injEq, Prod.mk.injEq] at hw
  obtain ⟨-, rfl⟩ := hw
  refine ⟨[r1.headD 0, r2.headD 0, r3.headD 0, r4.headD 0], ?_,
    allH_cons hl1 (allH_cons hl2 (allH_cons hl3 (allH_cons hl4 allH_nil))), rfl, ?_⟩
  · have q1 : (pinAt 20).run a = .ok (decI (r1.headD 0), a) := hp1
    have q2 : (pinAt 0).run a = .ok (decI (r2.headD 0), a) := hp2
    have q3 : (pinAt 29).run a = .ok (decI (r3.headD 0), a) := hp3
    have q4 : (pinAt 30).run a = .ok (decI (r4.headD 0), a) := hp4
    simp only [charOfNatEnvNames, natBleName_eq, pinEq, PIN_EQ, boolName, pinBool, PIN_BOOL,
      boolTrueName, pinBoolTrue, PIN_BOOL_TRUE, StateT.run_bind, q1, q2, q3, q4,
      L.Arena.except_ok_bind, StateT.run_pure]
    rfl
  · simp only [wrIW, UInt64.add_assoc, UInt64.reduceAdd]

end names

/-! ## The certificates' environment -/

section envGuard
variable {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv} {env : ConLeche.Env}
  {p : Prog}

/-- **`byte_lit_supported` under `StageC`**: its `CoreS` refinement (`byteLitSupported_call`)
lifted by `StageT.sim_byte`, `CheckOK` after from con-ron's `byteLitSupported_spec`. -/
theorem blsC (hB : ByteGuardProg p) {k : Nat} {m m' : Mem} {a : AState} {r : List Word}
    (hcall : callW p k "byte_lit_supported" [vis] m = some (r, m'))
    (hC : StageC dn vis fe env m a) :
    ∃ x a', (byteLitSupported fe).run a = .ok (x, a') ∧ StageC dn vis fe env m' a' ∧
      CoreStep env fe a a' ∧ IWGrow m m' ∧ decBool r = x ∧
      x = ConLeche.byteLitSupported env := by
  obtain ⟨x, a', hrun, hT, hg, -, hx, -⟩ := StageT.sim_byte hB.cl (f := "byte_lit_supported")
    (by decide) hC.stageT (fun _ _ _ hS h => byteLitSupported_call hB hS h) r m' hcall
  obtain ⟨hck, hxt, hp, hv⟩ := ConRon.Bridge.AM.of_run (P := fun t => t = a) rfl hrun
    (ConRon.Bridge.Core.byteLitSupported_spec a hC.check)
  exact ⟨x, a', hrun, StageC.of_T hT hck, ⟨hck, hxt, hp⟩, hg, hx, hv⟩

/-- **`str_cert_env_guard` under `StageC`** (con-ron's `strCertEnvGuard_spec`): the byte array
literal's support (`blsC`), the seven names stored (`strCertEnvNames_ref`, `namesStored_call`),
`List.utf8Encode` a level-free definition (`defnLpFree_call`), `ByteArray.IsValidUTF8`'s type
(`isValidUTF8TyOk_ref`). -/
theorem strCertEnvGuardC (hX : StrCertProg p) (hB : ByteGuardProg p) (hcl : LeafClosed p)
    {k : Nat} {m m' : Mem} {a : AState} {r : List Word}
    (hcall : callW p k "str_cert_env_guard" [vis] m = some (r, m'))
    (hC : StageC dn vis fe env m a) :
    ∃ x a', (strCertEnvGuard fe).run a = .ok (x, a') ∧ StageC dn vis fe env m' a' ∧
      CoreStep env fe a a' ∧ IWGrow m m' ∧ decW0B m' r x ∧
      x = ConLeche.strCertEnvGuard env := by
  have hfr := callW_leafFrame hcl (leaf_mem _ (by decide)) hcall
  have fin : ∀ x a', (strCertEnvGuard fe).run a = .ok (x, a') → StageR vis fe m' a' →
      StageC dn vis fe env m' a' ∧ CoreStep env fe a a' ∧ x = ConLeche.strCertEnvGuard env :=
    fun x a' hr hS => by
      obtain ⟨h1, h2, h3, h4⟩ := ConRon.Bridge.AM.of_run (P := fun t => t = a) rfl hr
        (ConRon.Bridge.Core.strCertEnvGuard_spec a hC.check)
      exact ⟨StageC.of_core hC hS hfr ⟨h1, h2, h3⟩, ⟨h1, h2, h3⟩, h4⟩
  cases k with
  | zero => rw [callW_zero] at hcall; cases hcall
  | succ k =>
  have hw := callW_model (M := fun mm => strCertEnvGuardW p (k + 1) mm vis)
    (strCertEnvGuard_specW p hX.lStrCertEnvGuard (k + 1) · vis) hcall
  rw [strCertEnvGuardW.arm1] at hw
  have h10 : (1 : Word) ≠ 0 := by decide
  -- the byte array literal's support
  obtain ⟨r1, m1, h1, hw⟩ := ntBW_some hw
  obtain ⟨x1, a1, hrun1, hC1, -, hg1, hx1, -⟩ := blsC hB h1 hC
  by_cases z1 : r1.headD 0 = 0
  · rw [ite_eq_left z1] at hw
    simp only [Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hx1' : x1 = false := by rw [← hx1]; exact decBool_false_of z1
    have hrun : (strCertEnvGuard fe).run a = .ok (false, a1) := by
      simp only [strCertEnvGuard, StateT.run_bind, hrun1, L.Arena.except_ok_bind, hx1',
        Bool.not_false, ite_true]
      rfl
    obtain ⟨hCf, cs, hx⟩ := fin _ _ hrun hC1.stage
    exact ⟨false, a1, hrun, hCf, cs, hg1, by simp [decW0B], hx⟩
  rw [ite_eq_right z1] at hw
  have hx1' : x1 = true := by rw [← hx1]; exact decBool_true_of z1
  -- the names
  obtain ⟨r2, m2, h2, hw⟩ := ntBW_some hw
  obtain ⟨ns, a2, hrun2, hS2, hg2, hdn⟩ := strCertEnvNames_ref hX k m1 a1 r2 m2 hC1.stage h2
  obtain ⟨r3, m3, h3, hw⟩ := ntBW_some hw
  obtain ⟨e3, hr3⟩ := namesStored_call hX hS2.check.env hS2.iw.iwSize ns _ _ k r3 m3 hdn.1 h3
  subst m3
  have hrun12 : (strCertEnvGuard fe).run a = (do
      if !namesStored fe ns then pure false else do
        let ue ← pinListUtf8Encode
        if !defnLpFree (fe.find? ue) then pure false else do
          let iv ← pinByteArrayIsValidUtf8
          isValidUTF8TyOk (fe.find? iv) : AM Bool).run a2 := by
    simp only [strCertEnvGuard, StateT.run_bind, hrun1, L.Arena.except_ok_bind, hx1',
      Bool.not_true, Bool.false_eq_true, ite_false, hrun2]
  cases hns : namesStored fe ns with
  | false =>
    simp only [hr3, hns, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hrun : (strCertEnvGuard fe).run a = .ok (false, a2) := by
      rw [hrun12, hns]; rfl
    obtain ⟨hCf, cs, hx⟩ := fin _ _ hrun hS2
    exact ⟨false, a2, hrun, hCf, cs, hg1.trans hg2, by simp [decW0B], hx⟩
  | true =>
  simp only [hr3, hns, ↓reduceIte, h10] at hw
  -- `List.utf8Encode` a level-free definition
  obtain ⟨r4, m4, h4, hw⟩ := ntBW_some hw
  obtain ⟨e4, hl4, hp4⟩ := pinAtCallS hX.lPinAt hS2.check.pins h4
  subst m4
  obtain ⟨r5, m5, h5, hw⟩ := ntBW_some hw
  obtain ⟨e5, hfd5⟩ := envFind_call hX.toMasterProg _ hl4 hS2.check.env h5
  subst m5
  obtain ⟨r6, m6, h6, hw⟩ := ntBW_some hw
  obtain ⟨e6, hr6⟩ := defnLpFree_call hX hfd5 h6
  subst m6
  have q4 : (pinListUtf8Encode).run a2 = .ok (decI (r4.headD 0), a2) := hp4
  cases hdl : defnLpFree (fe.find? (decI (r4.headD 0))) with
  | false =>
    simp only [hr6, hdl, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hrun : (strCertEnvGuard fe).run a = .ok (false, a2) := by
      rw [hrun12, hns]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, StateT.run_bind, q4,
        L.Arena.except_ok_bind, hdl, Bool.not_false, ite_true]
      rfl
    obtain ⟨hCf, cs, hx⟩ := fin _ _ hrun hS2
    exact ⟨false, a2, hrun, hCf, cs, hg1.trans hg2, by simp [decW0B], hx⟩
  | true =>
  simp only [hr6, hdl, ↓reduceIte, h10] at hw
  -- `ByteArray.IsValidUTF8 : ByteArray → Prop`
  obtain ⟨r7, m7, h7, hw⟩ := ntBW_some hw
  obtain ⟨e7, hl7, hp7⟩ := pinAtCallS hX.lPinAt hS2.check.pins h7
  subst m7
  obtain ⟨r8, m8, h8, hw⟩ := ntBW_some hw
  obtain ⟨e8, hfd8⟩ := envFind_call hX.toMasterProg _ hl7 hS2.check.env h8
  subst m8
  obtain ⟨r9, m9, h9, hw⟩ := ntBW_some hw
  simp only [Option.some.injEq, Prod.mk.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  obtain ⟨x9, a9, hrun9, hS9, hg9, hd9⟩ :=
    isValidUTF8TyOk_ref hX _ _ _ k m2 a2 r9 m9 ⟨hS2, hfd8⟩ h9
  have q7 : (pinByteArrayIsValidUtf8).run a2 = .ok (decI (r7.headD 0), a2) := hp7
  have hrun : (strCertEnvGuard fe).run a = .ok (x9, a9) := by
    rw [hrun12, hns]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, StateT.run_bind, q4,
      L.Arena.except_ok_bind, hdl, q7]
    exact hrun9
  obtain ⟨hCf, cs, hx⟩ := fin _ _ hrun hS9
  exact ⟨x9, a9, hrun, hCf, cs, hg1.trans (hg2.trans hg9),
    by simpa only [decW0B, List.headD_cons] using hd9, hx⟩

end envGuard

/-! ## One certificate's guards -/

section litGuard
variable {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv} {env : ConLeche.Env}
  {p : Prog}

/-- **`lit_cert_guard` under `StageC`** (con-ron's `litCertGuard_runsC`): the proof's ground
guards (`ggC`), the hypotheses' constants (`cra_refT`), the conclusion's (`crfF_okT`). -/
theorem litCertGuardC (hX : StrCertProg p) (hkp : CrKeep p) (hcrf : L.Ind.CrfF p)
    {ho hl concl proof : Word} {hyps : List EIdx} {HS : List ConLeche.Expr} {C P : ConLeche.Expr}
    {k : Nat} {m m' : Mem} {a : AState} {r : List Word}
    (hcall : callW p k "lit_cert_guard" [vis, ho, hl, concl, proof] m = some (r, m'))
    (hC : StageC dn vis fe env m a) (hcc : H concl) (hpr : H proof)
    (hd : decHL m ho.toNat hl.toNat = some hyps) (hb : ho.toNat + hl.toNat ≤ iwTop m)
    (hh : Frontend.denoteEList a.store hyps = some HS)
    (hc : denoteE a.store (decI concl) = some C) (hp : denoteE a.store (decI proof) = some P)
    (hCr : L.Stubs.CrOK m) :
    ∃ x a', (litCertGuard fe hyps (decI concl) (decI proof)).run a = .ok (x, a') ∧
      StageC dn vis fe env m' a' ∧ CoreStep env fe a a' ∧ IWGrow m m' ∧ decW0B m' r x ∧
      x = ConLeche.strCertGuard env HS C P := by
  have fin := ConRon.Bridge.litCertGuard_runsC hC.check hh hc hp
  have hD6 := hX.toDmProg8.toDmProg7.toDmProg6
  cases k with
  | zero => rw [callW_zero] at hcall; cases hcall
  | succ k =>
  have hw := callW_model (M := fun mm => litCertGuardW p (k + 1) mm vis ho hl concl proof)
    (litCertGuard_specW p hX.lLitCertGuard (k + 1) · vis ho hl concl proof) hcall
  rw [litCertGuardW.arm1] at hw
  -- the proof's ground guards
  obtain ⟨r1, m1, h1, hw⟩ := ntBW_some hw
  obtain ⟨x1, a1, hrun1, hC1, c1, hg1, hd1, -⟩ := ggC hD6 hcrf h1 hC hpr hp hCr
  have hCr1 := hkp.call (im_mem _ rfl) h1 hCr
  by_cases z1 : r1.headD 0 = 0
  · rw [ite_eq_left z1] at hw
    simp only [Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hx1 := decW0B_false hd1 z1
    have hrun : (litCertGuard fe hyps (decI concl) (decI proof)).run a = .ok (false, a1) := by
      simp only [litCertGuard, StateT.run_bind, hrun1, L.Arena.except_ok_bind, hx1,
        Bool.not_false, ite_true]
      rfl
    obtain ⟨cs, hx⟩ := fin _ _ hrun
    exact ⟨false, a1, hrun, hC1, cs, hg1, decW0B_of_false _, hx⟩
  rw [ite_eq_right z1] at hw
  have hx1 := decW0B_true hd1 z1
  -- the hypotheses' constants
  obtain ⟨r2, m2, h2, hw⟩ := ntBW_some hw
  have hd1' : decHL m1 ho.toNat hl.toNat = some hyps := by rw [decHL_grow hg1 hb]; exact hd
  obtain ⟨x2, a2, hrun2, ⟨hT2, hg2, hd2⟩, hCr2⟩ := cra_refT hD6.toDmProg5 hcrf hyps ho hl k m1 a1
    r2 m2 hC1.stageT hCr1 hd1' (Nat.le_trans hb hg1.iw) h2
  obtain ⟨c2, -⟩ := runsC_step (ConRon.Bridge.constsResolveAll_runsC _ _ hC1.check
    (ConRon.Bridge.denoteEList_ext c1.ext _ _ hh)) hrun2
  have hC2 := StageC.of_T hT2 c2.ok
  have hrun12 : (litCertGuard fe hyps (decI concl) (decI proof)).run a =
      (do if !(← constsResolveAll fe hyps) then pure false
          else constsResolveFFast fe (decI concl) : AM Bool).run a1 := by
    simp only [litCertGuard, StateT.run_bind, hrun1, L.Arena.except_ok_bind, hx1,
      Bool.not_true, Bool.false_eq_true, ite_false]
  by_cases z2 : r2.headD 0 = 0
  · rw [ite_eq_left z2] at hw
    simp only [Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hx2 := decW0B_false hd2 z2
    have hrun : (litCertGuard fe hyps (decI concl) (decI proof)).run a = .ok (false, a2) := by
      rw [hrun12]
      simp only [StateT.run_bind, hrun2, L.Arena.except_ok_bind, hx2, Bool.not_false, ite_true]
      rfl
    obtain ⟨cs, hx⟩ := fin _ _ hrun
    exact ⟨false, a2, hrun, hC2, cs, hg1.trans hg2, decW0B_of_false _, hx⟩
  rw [ite_eq_right z2] at hw
  have hx2 := decW0B_true hd2 z2
  -- the conclusion's constants
  obtain ⟨r3, m3, h3, hw⟩ := ntBW_some hw
  simp only [Option.some.injEq, Prod.mk.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  obtain ⟨x3, a3, hrun3, ⟨hT3, hg3, hd3⟩, -⟩ := crfF_okT dn vis fe concl hcc m2 m3 a2 r3
    (crfF_of_callW hcrf h3) ⟨hC2.stageT, hCr2.crMemo⟩
  obtain ⟨c3, -⟩ := runsC_step (ConRon.Bridge.crF_runsC hC2.check
    (ConRon.Bridge.denote_ext hc (c1.trans c2).ext)) hrun3
  have hrun : (litCertGuard fe hyps (decI concl) (decI proof)).run a = .ok (x3, a3) := by
    rw [hrun12]
    simp only [StateT.run_bind, hrun2, L.Arena.except_ok_bind, hx2, Bool.not_true,
      Bool.false_eq_true, ite_false]
    exact hrun3
  obtain ⟨cs, hx⟩ := fin _ _ hrun
  exact ⟨x3, a3, hrun, StageC.of_T hT3 c3.ok, cs, hg1.trans (hg2.trans hg3),
    by simpa only [decW0B, List.headD_cons] using hd3, hx⟩

end litGuard

end L.Ind
