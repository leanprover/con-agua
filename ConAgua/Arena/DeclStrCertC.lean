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
one variant's attempt (`cs_ref`, `strCertsAt_ref`), the variant loop (`csl_ref`) and the gate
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

/-! ## A variant's guards -/

section pinGuard
variable {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv} {env : ConLeche.Env}
  {p : Prog}

theorem iw_mem_leafA : ((IW : ArrId) : TieredArray) ∈ leafA := by
  simp only [leafA, List.mem_filter]
  exact ⟨by simp only [L.checkerWordArrays]; decide, by decide⟩

theorem c200_mem_leafC : (200 : Word) ∈ leafC := by
  simp only [leafC, List.mem_map, List.mem_filter, List.mem_range]
  exact ⟨200, by decide, rfl⟩

/-- `EREC⦃r + x⦄` anywhere in the variant's 54-word record is the tier-0 word (`PinSetR.rd2`
for the literal fields at `40 ‥ 53` too). -/
theorem PinSetR.rdLit {m : Mem} {r : Word} {ip : INatOpPinSet} (h : PinSetR m r ip) (hI : IWOK m)
    {x : Word} (hx : x.toNat < 54) : erRd m (r + x) = rdW (m.arr64 EREC) (r + x) := by
  have hb := h.1; have ht := erTop_lt m
  exact erRd_lo hI (by rw [UInt64.toNat_add]; omega)

/-- The variant's `String` proofs: the `EREC` slice at `EREC⦃r + 42⦄`, `EREC⦃r + 43⦄`. -/
theorem PinSetR.strProofs {m : Mem} {r : Word} {ip : INatOpPinSet} (h : PinSetR m r ip)
    (hI : IWOK m) : L.Rom.SliceR m (erRd m (r + 42)) (erRd m (r + 43)) ip.stringProofs := by
  have := h.2.2.2.2.2.1 0 (by decide)
  unfold L.Rom.HdrR at this
  have e1 : r + 24 + 8 + 2 * UInt64.ofNat (5 + 0) = r + 42 := by
    rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
  have e2 : r + 24 + 9 + 2 * UInt64.ofNat (5 + 0) = r + 43 := by
    rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
  rw [e1, e2] at this
  rw [PinSetR.rdLit h hI (by decide), PinSetR.rdLit h hI (by decide)]
  exact this

/-- The variant's `String` type pins: the `EREC` pairs at `EREC⦃r + 48⦄`, `EREC⦃r + 49⦄`. -/
theorem PinSetR.strTypePins {m : Mem} {r : Word} {ip : INatOpPinSet} (h : PinSetR m r ip)
    (hI : IWOK m) : L.Rom.TPinsR m (erRd m (r + 48)) (erRd m (r + 49)) ip.stringTypePins := by
  have := h.2.2.2.2.2.2 0 (by decide)
  unfold L.Rom.THdrR at this
  have e1 : r + 14 + 24 + 2 * UInt64.ofNat (5 + 0) = r + 48 := by
    rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
  have e2 : r + 14 + 25 + 2 * UInt64.ofNat (5 + 0) = r + 49 := by
    rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
  rw [e1, e2] at this
  rw [PinSetR.rdLit h hI (by decide), PinSetR.rdLit h hI (by decide)]
  exact this

/-- The variant's `String` pin, at `EREC⦃r + 40⦄`. -/
theorem PinSetR.strPin {m : Mem} {r : Word} {ip : INatOpPinSet} (h : PinSetR m r ip)
    (hI : IWOK m) : erRd m (r + 40) = ip.stringPin.word.toUInt64 := by
  have := h.2.2.2.2.1.2.2 0 (by simp [L.Rom.litPinsOf])
  rw [PinSetR.rdLit h hI (by decide)]
  simpa [L.Rom.litPinsOf] using this

/-- **`str_pin_guard_go` under `StageC`** (con-ron's `strPinGuardGo_runsC`): per statement record
and proof, `litCertGuardC`; the shorter list ends it. -/
theorem strPinGuardGoC (hX : StrCertProg p) (hkp : CrKeep p) (hcrf : L.Ind.CrfF p) :
    ∀ (stmts : List (Nat × List EIdx × EIdx))
      (xs : List (Nat × List ConLeche.Expr × ConLeche.Expr)) (proofs : List EIdx)
      (ps : List ConLeche.Expr) (so sl po pl : Word) (k : Nat) (m : Mem) (a : AState)
      (res : List Word) (m' : Mem), StageC dn vis fe env m a → L.Stubs.CrOK m →
      PtrsL Stmt4At m so.toNat sl.toNat stmts → decHL m po.toNat pl.toNat = some proofs →
      po.toNat + pl.toNat ≤ iwTop m →
      ConRon.Bridge.Core.denoteStmts a.store stmts = some xs →
      Frontend.denoteEList a.store proofs = some ps →
      callW p k "str_pin_guard_go" [vis, so, sl, po, pl] m = some (res, m') →
      ∃ x a', (strPinGuardGo fe stmts proofs).run a = .ok (x, a') ∧
        StageC dn vis fe env m' a' ∧ CoreStep env fe a a' ∧ IWGrow m m' ∧ decW0B m' res x ∧
        x = ConRon.Bridge.strPinGuardGoP env xs ps := by
  intro stmts
  induction stmts with
  | nil =>
    intro xs proofs ps so sl po pl k m a res m' hC _ hs _ _ hsd hpr hc'
    have fin := ConRon.Bridge.strPinGuardGo_runsC [] xs proofs ps a hC.check hsd hpr
    have hsl : sl = 0 := UInt64.toNat_inj.mp (by have := hs.2.1; simpa using this)
    cases k with
    | zero => rw [callW_zero] at hc'; cases hc'
    | succ k =>
    have hw := callW_model (M := fun mq => strPinGuardGoW p (k + 1) mq vis so sl po pl)
      (strPinGuardGo_specW p hX.lStrPinGuardGo (k + 1) · vis so sl po pl) hc'
    rw [strPinGuardGoW.arm1 _ _ _ _ _ _ _ _ (Or.inl hsl)] at hw
    simp only [Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hrun : (strPinGuardGo fe [] proofs).run a = .ok (true, a) := by
      simp only [strPinGuardGo]; rfl
    obtain ⟨cs, hx⟩ := fin _ _ hrun
    exact ⟨true, a, hrun, hC, cs, IWGrow.refl _, by simp [decW0B], hx⟩
  | cons st srest ih =>
    intro xs proofs ps so sl po pl k m a res m' hC hCr hs hd hb hsd hpr hc'
    have fin := ConRon.Bridge.strPinGuardGo_runsC (st :: srest) xs proofs ps a hC.check hsd hpr
    have hS := hC.stage
    obtain ⟨hsl0, q, hq0, -, hstm, hrest, hso1, hsl1⟩ := PtrsL.cons hs
    cases k with
    | zero => rw [callW_zero] at hc'; cases hc'
    | succ k =>
    have hw := callW_model (M := fun mq => strPinGuardGoW p (k + 1) mq vis so sl po pl)
      (strPinGuardGo_specW p hX.lStrPinGuardGo (k + 1) · vis so sl po pl) hc'
    rcases st with ⟨vars, hyps, concl⟩
    cases proofs with
    | nil =>
      have hpl : pl = 0 :=
        UInt64.toNat_inj.mp (by have := decHL_length m hd; simp at this ⊢; omega)
      rw [strPinGuardGoW.arm1 _ _ _ _ _ _ _ _ (Or.inr hpl)] at hw
      simp only [Option.some.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      have hrun : (strPinGuardGo fe ((vars, hyps, concl) :: srest) []).run a = .ok (true, a) := by
        simp only [strPinGuardGo]; rfl
      obtain ⟨cs, hx⟩ := fin _ _ hrun
      exact ⟨true, a, hrun, hC, cs, IWGrow.refl _, by simp [decW0B], hx⟩
    | cons pf pfs =>
    obtain ⟨px, pxs, hpx, hpxs, rfl⟩ := ConRon.Bridge.denoteEList_cons hpr
    obtain ⟨hpl0, hpwlt, rfl, hdrest⟩ := decHL_cons_iw hS.iw.iwSize hd
    rw [strPinGuardGoW.arm2 _ _ _ _ _ _ _ _ (by rintro (h | h); exact hsl0 h; exact hpl0 h)] at hw
    obtain ⟨v, ho, hl, c, hW, -, hbh, hdh, hc, rfl⟩ := hstm
    simp only [ConRon.Bridge.Core.denoteStmts, ConRon.Bridge.Core.denoteStmt,
      opt2_eq_some_iff] at hsd
    obtain ⟨x, xr, ⟨HS, C, hHS, hC', rfl⟩, hxr, rfl⟩ := hsd
    have hlt : iwTop m < 2 ^ 64 := UInt64.toNat_lt _
    have hW4 := hW.1
    simp only [List.length_cons, List.length_nil] at hW4
    have e1 : (q + 1).toNat = q.toNat + 1 := L.toNat_add_of_lt _ _ (by simp; omega)
    have e2 : (q + 2).toNat = q.toNat + 2 := L.toNat_add_of_lt _ _ (by simp; omega)
    have e3 : (q + 3).toNat = q.toNat + 3 := L.toNat_add_of_lt _ _ (by simp; omega)
    rw [hq0, hW.rd (j := 1) (by simp) e1, hW.rd (j := 2) (by simp) e2,
      hW.rd (j := 3) (by simp) e3] at hw
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hw
    -- the certificate's guards
    obtain ⟨r1, m1, h1, hw⟩ := ntBW_some hw
    obtain ⟨x1, a1, hrun1, hC1, c1, hg1, hd1, -⟩ :=
      litCertGuardC hX hkp hcrf h1 hC hc hpwlt hdh hbh hHS hC' hpx hCr
    have hrun1' : (litCertGuard fe hyps (decE c) (decI (rdW (m.arr64 IW) po))).run a =
        .ok (x1, a1) := hrun1
    have hCr1 := hkp.call (im_mem _ rfl) h1 hCr
    by_cases z1 : r1.headD 0 = 0
    · rw [ite_eq_left z1] at hw
      simp only [Option.some.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      have hx1 := decW0B_false hd1 z1
      have hrun : (strPinGuardGo fe ((vars, hyps, decE c) :: srest)
          (decI (rdW (m.arr64 IW) po) :: pfs)).run a = .ok (false, a1) := by
        simp only [strPinGuardGo, StateT.run_bind, hrun1', L.Arena.except_ok_bind, hx1,
          Bool.false_eq_true, ite_false]
        rfl
      obtain ⟨cs, hx⟩ := fin _ _ hrun
      exact ⟨false, a1, hrun, hC1, cs, hg1, decW0B_of_false _, hx⟩
    rw [ite_eq_right z1] at hw
    have hx1 := decW0B_true hd1 z1
    -- the rest
    obtain ⟨r2, m2, h2, hw⟩ := ntBW_some hw
    simp only [Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hlpos : 0 < pl.toNat :=
      Nat.pos_of_ne_zero (fun e' => hpl0 (UInt64.toNat_inj.mp (by simpa using e')))
    have hpo1 : (po + 1).toNat = po.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    have hpl1 : (pl - 1).toNat = pl.toNat - 1 := by
      have hlen := decHL_length m hd
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp at hlen ⊢; omega)]
      simp
    have hdr1 : decHL m1 (po + 1).toNat (pl - 1).toNat = some pfs := by
      rw [decHL_grow hg1 (by rw [hpo1, hpl1]; omega)]; exact hdrest
    obtain ⟨x2, a2, hrun2, hC2, c2, hg2, hd2, hx2⟩ := ih xr pfs pxs (so + 1) (sl - 1) (po + 1)
      (pl - 1) k m1 a1 r2 m2 hC1 hCr1 (PtrsL.grow (fun _ _ _ _ h hg => h.grow hg) hrest hg1)
      hdr1 (by rw [hpo1, hpl1]; have := hg1.iw; omega)
      (ConRon.Bridge.Core.denoteStmts_ext c1.ext _ _ hxr)
      (ConRon.Bridge.denoteEList_ext c1.ext _ _ hpxs) h2
    have hrun : (strPinGuardGo fe ((vars, hyps, decE c) :: srest)
        (decI (rdW (m.arr64 IW) po) :: pfs)).run a = .ok (x2, a2) := by
      simp only [strPinGuardGo, StateT.run_bind, hrun1', L.Arena.except_ok_bind, hx1, ite_true]
      exact hrun2
    obtain ⟨cs, hx⟩ := fin _ _ hrun
    exact ⟨x2, a2, hrun, hC2, cs, hg1.trans hg2, by simpa only [decW0B, List.headD_cons] using hd2,
      hx⟩

/-- **`str_pin_guard` under `StageC`** (con-ron's `strPinGuard_runsC`): the variant's `String`
proofs copied to `IW` (`er_to_iw`), their guards (`strPinGuardGoC`), the type pins' guard
(`tpsgC`), the pin's ground guards (`ggC`). -/
theorem strPinGuardC (hX : StrCertProg p) (hcl : LeafClosed p) (hkp : CrKeep p)
    (hcrf : L.Ind.CrfF p) {stmts : List (Nat × List EIdx × EIdx)} {so sl ps : Word}
    {ip : INatOpPinSet} {psP : ConLeche.NatOpPinSet} {k : Nat} {m m' : Mem} {a : AState}
    {r : List Word} (hcall : callW p k "str_pin_guard" [vis, so, sl, ps] m = some (r, m'))
    (hC : StageC dn vis fe env m a) (hCr : L.Stubs.CrOK m)
    (hst : PtrsL Stmt4At m so.toNat sl.toNat stmts)
    (hsd : ConRon.Bridge.Core.denoteStmts a.store stmts = some ConLeche.strCertStmts)
    (hP : PinSetR m ps ip) (hps : PinSetDenote a.store ip psP) :
    ∃ x a', (strPinGuard fe stmts ip).run a = .ok (x, a') ∧ StageC dn vis fe env m' a' ∧
      CoreStep env fe a a' ∧ IWGrow m m' ∧ decW0B m' r x ∧
      x = ConLeche.strPinGuard env psP := by
  have fin := ConRon.Bridge.strPinGuard_runsC hC.check hsd hps
  have hD6 := hX.toDmProg8.toDmProg7.toDmProg6
  cases k with
  | zero => rw [callW_zero] at hcall; cases hcall
  | succ k =>
  have hw := callW_model (M := fun mq => strPinGuardW p (k + 1) mq vis so sl ps)
    (strPinGuard_specW p hX.lIwAlloc hX.lErCopy hX.lErToIw hX.lStrPinGuard (k + 1) · vis so sl ps)
    hcall
  rw [strPinGuardW.arm1] at hw
  simp only [erRd_foldN] at hw
  -- the proofs, copied
  obtain ⟨r1, m1, h1, hw⟩ := ntBW_some hw
  obtain ⟨hS1, hg1, hd1, ht1, -⟩ := erToIwW_stage h1 hC.stage
    (sliceR_hslice (PinSetR.strProofs hP hC.stage.iw) hC.stage.iw)
  have hfr1 := erToIwW_iwFr h1
  have hC1 := StageC.of_core hC hS1 (hfr1.mono (fun b hb => by
    simp only [List.mem_singleton] at hb; subst hb; exact iw_mem_leafA) (fun x hx => by
    simp only [List.mem_singleton] at hx; subst hx; exact c200_mem_leafC)) (CoreStep.refl hC.check)
  have hCr1 := CrOK.frame hCr hfr1 (by decide) (by decide)
  -- their guards
  obtain ⟨r2, m2, h2, hw⟩ := ntBW_some hw
  obtain ⟨x2, a2, hrun2, hC2, c2, hg2, hd2, -⟩ := strPinGuardGoC hX hkp hcrf stmts _ _ _ so sl
    (r1.headD 0) (r1.tail.headD 0) k m1 a r2 m2 hC1 hCr1 (PtrsL.grow (fun _ _ _ _ h hg => h.grow hg)
      hst hg1) hd1 (by omega) hsd hps.stringProofs h2
  have hCr2 := hkp.call (im_mem _ rfl) h2 hCr1
  have hG2 : IWGrow m m2 := hg1.trans hg2
  by_cases z2 : r2.headD 0 = 0
  · rw [ite_eq_left z2] at hw
    simp only [Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hx2 := decW0B_false hd2 z2
    have hrun : (strPinGuard fe stmts ip).run a = .ok (false, a2) := by
      simp only [strPinGuard, StateT.run_bind, hrun2, L.Arena.except_ok_bind, hx2,
        Bool.not_false, ite_true]
      rfl
    obtain ⟨cs, hx⟩ := fin _ _ hrun
    exact ⟨false, a2, hrun, hC2, cs, hG2, decW0B_of_false _, hx⟩
  rw [ite_eq_right z2] at hw
  have hx2 := decW0B_true hd2 z2
  -- the type pins
  have hP2 := PinSetR.grow hP hG2
  have hps2 := (ConRon.Bridge.PinsDenote.mono c2.ext [ip] [psP] ⟨hps, trivial⟩).1
  obtain ⟨r3, m3, h3, hw⟩ := ntBW_some hw
  obtain ⟨x3, a3, hrun3, hC3, c3, hg3, hd3⟩ := tpsgC hD6 hcl hkp hcrf ip.stringTypePins _ _ _ k
    m2 a2 r3 m3 hC2 hCr2 (PinSetR.strTypePins hP2 hC2.stage.iw) hps2.stringTypePins h3
  have hCr3 := hkp.call (im_mem _ rfl) h3 hCr2
  have hG3 : IWGrow m m3 := hG2.trans hg3
  have hrun23 : (strPinGuard fe stmts ip).run a =
      (do if !(← typePinsGuard fe ip.stringTypePins) then pure false
          else groundGuards fe ip.stringPin : AM Bool).run a2 := by
    simp only [strPinGuard, StateT.run_bind, hrun2, L.Arena.except_ok_bind, hx2, Bool.not_true,
      Bool.false_eq_true, ite_false]
  by_cases z3 : r3.headD 0 = 0
  · rw [ite_eq_left z3] at hw
    simp only [Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hx3 := decW0B_false hd3 z3
    have hrun : (strPinGuard fe stmts ip).run a = .ok (false, a3) := by
      rw [hrun23]
      simp only [StateT.run_bind, hrun3, L.Arena.except_ok_bind, hx3, Bool.not_false, ite_true]
      rfl
    obtain ⟨cs, hx⟩ := fin _ _ hrun
    exact ⟨false, a3, hrun, hC3, cs, hG3, decW0B_of_false _, hx⟩
  rw [ite_eq_right z3] at hw
  have hx3 := decW0B_true hd3 z3
  -- the pin's ground guards
  have hP3 := PinSetR.grow hP hG3
  have hps3 := (ConRon.Bridge.PinsDenote.mono (c2.trans c3).ext [ip] [psP] ⟨hps, trivial⟩).1
  rw [PinSetR.strPin hP3 hC3.stage.iw] at hw
  obtain ⟨r4, m4, h4, hw⟩ := ntBW_some hw
  simp only [Option.some.injEq, Prod.mk.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  obtain ⟨x4, a4, hrun4, hC4, c4, hg4, hd4, -⟩ := ggC hD6 hcrf h4 hC3 (L.Arena.idx_word_lt32 _)
    (by rw [decI_word]; exact hps3.stringPin) hCr3
  rw [decI_word] at hrun4
  have hrun : (strPinGuard fe stmts ip).run a = .ok (x4, a4) := by
    rw [hrun23]
    simp only [StateT.run_bind, hrun3, L.Arena.except_ok_bind, hx3, Bool.not_true,
      Bool.false_eq_true, ite_false]
    exact hrun4
  obtain ⟨cs, hx⟩ := fin _ _ hrun
  exact ⟨x4, a4, hrun, hC4, cs, hG3.trans hg4, by simpa only [decW0B, List.headD_cons] using hd4,
    hx⟩

end pinGuard

/-! ## One variant's attempt -/

section certs
variable {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv} {env : ConLeche.Env}
  {p : Prog}

/-- **`check_str_certs` refines `checkStrCerts` under `StageC`, both outcomes** (con-ron's
`checkStrCerts_bridge_aux`), by induction on the statement records: the guards (`litCertGuardC`),
the applied proof (`strCertApplied_ref`), its type and the comparison with the conclusion at
depth 4 by the knot's `StageT` sims (`cm_ref`'s steps). -/
theorem cs_ref (hX : StrCertProg p) (hq : KnotStageProg p) (hcl : LeafClosed p) (hkp : CrKeep p)
    (hcrf : L.Ind.CrfF p) (henv : ConLeche.EnvWF env) :
    ∀ (ss : List (Nat × List EIdx × EIdx)) (xs : List (Nat × List ConLeche.Expr × ConLeche.Expr))
      (proofs : List EIdx) (ps : List ConLeche.Expr) (so sl po pl : Word) (k : Nat),
      k ≤ 2 ^ 62 → ∀ (m : Mem) (a : AState), StageC dn vis fe env m a → L.Stubs.CrOK m →
      PtrsL Stmt4At m so.toNat sl.toNat ss → decHL m po.toNat pl.toNat = some proofs →
      po.toNat + pl.toNat ≤ iwTop m → ConRon.Bridge.Core.denoteStmts a.store ss = some xs →
      Frontend.denoteEList a.store proofs = some ps →
      (∀ st ∈ xs, (∀ hyp ∈ st.2.1, hyp.wscopedB 2 = true) ∧ st.2.2.wscopedB 4 = true) →
      RefE (CoreStubsE p) (checkStrCertsE p k m vis so sl po pl) (checkStrCerts V fe ss proofs) a
        (fun v x a' => DmPost dn vis fe env m a v.1 v.2 x a') := by
  intro ss
  induction ss with
  | nil =>
    intro xs proofs ps so sl po pl k hk m a hC hCr hs hd hb hsd hpr hwq
    have hsl : sl = 0 := UInt64.toNat_inj.mp (by have := hs.2.1; simpa using this)
    cases k with
    | zero => rw [checkStrCertsE.eq_1]; exact RefE.of_cls0 (by simp)
    | succ k =>
    cases proofs with
    | nil =>
      have hpl : pl = 0 :=
        UInt64.toNat_inj.mp (by have := decHL_length m hd; simp at this ⊢; omega)
      rw [checkStrCertsE.arm1 p k m vis so sl po pl ⟨hsl, hpl⟩]
      exact RefE.ret rfl ⟨hC, CoreStep.refl hC.check, IWGrow.refl _, by simp [decW0B], hCr⟩
    | cons pf pfs =>
      have hpl : pl ≠ 0 := fun e => by
        have := decHL_length m hd; rw [e] at this; simp at this
      rw [checkStrCertsE.arm2 p k m vis so sl po pl (fun h => hpl h.2) (Or.inl hsl)]
      exact RefE.ret rfl ⟨hC, CoreStep.refl hC.check, IWGrow.refl _, by simp [decW0B], hCr⟩
  | cons st ss ih =>
    rcases st with ⟨vars, hyps, concl⟩
    intro xs proofs ps so sl po pl k hk m a hC hCr hs hd hb hsd hpr hwq
    have hS := hC.stage
    obtain ⟨hsl0, q, hq0, -, hstm, hrest, hso1, hsl1⟩ := PtrsL.cons hs
    simp only [ConRon.Bridge.Core.denoteStmts, ConRon.Bridge.Core.denoteStmt,
      opt2_eq_some_iff] at hsd
    obtain ⟨x, xrest, ⟨HS, C, hHS, hC', rfl⟩, hxr, rfl⟩ := hsd
    obtain ⟨hwh, hwc⟩ := hwq (ConRon.Bridge.Core.stmtE vars HS C) (by simp)
    simp only [ConRon.Bridge.Core.stmtE] at hwh hwc
    cases k with
    | zero => rw [checkStrCertsE.eq_1]; exact RefE.of_cls0 (by simp)
    | succ k =>
    have hk' : k ≤ 2 ^ 62 := by omega
    cases proofs with
    | nil =>
      have hpl : pl = 0 :=
        UInt64.toNat_inj.mp (by have := decHL_length m hd; simp at this ⊢; omega)
      rw [checkStrCertsE.arm2 p k m vis so sl po pl (fun h => hsl0 h.1) (Or.inr hpl)]
      exact RefE.ret rfl ⟨hC, CoreStep.refl hC.check, IWGrow.refl _, by simp [decW0B], hCr⟩
    | cons pf pfs =>
    obtain ⟨px, pxs, hpx, hpxs, rfl⟩ := ConRon.Bridge.denoteEList_cons hpr
    obtain ⟨hpl0, hpwlt, rfl, hdrest⟩ := decHL_cons_iw hS.iw.iwSize hd
    obtain ⟨v, ho, hl, c, hW, hv, hbh, hdh, hc, rfl⟩ := hstm
    rw [checkStrCertsE.arm3 p k m vis so sl po pl (fun h => hsl0 h.1)
      (by rintro (h | h); exact hsl0 h; exact hpl0 h)]
    have hlt : iwTop m < 2 ^ 64 := UInt64.toNat_lt _
    have hW4 := hW.1
    simp only [List.length_cons, List.length_nil] at hW4
    have e1 : (q + 1).toNat = q.toNat + 1 := L.toNat_add_of_lt _ _ (by simp; omega)
    have e2 : (q + 2).toNat = q.toNat + 2 := L.toNat_add_of_lt _ _ (by simp; omega)
    have e3 : (q + 3).toNat = q.toNat + 3 := L.toNat_add_of_lt _ _ (by simp; omega)
    have rq0 : rdW (m.arr64 IW) q = v := hW.rd (j := 0) (by simp) (by simp)
    have rq1 : rdW (m.arr64 IW) (q + 1) = ho := hW.rd (j := 1) (by simp) e1
    have rq2 : rdW (m.arr64 IW) (q + 2) = hl := hW.rd (j := 2) (by simp) e2
    have rq3 : rdW (m.arr64 IW) (q + 3) = c := hW.rd (j := 3) (by simp) e3
    have hlpos : 0 < pl.toNat :=
      Nat.pos_of_ne_zero (fun e' => hpl0 (UInt64.toNat_inj.mp (by simpa using e')))
    have hpo1 : (po + 1).toNat = po.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    have hpl1 : (pl - 1).toNat = pl.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp
    have hpo : po.toNat < iwTop m := by omega
    rw [hq0, rq1, rq2, rq3]
    simp only [checkStrCerts]
    -- the guards
    refine RefE.bindLift (fun _ => checkStrCertsE.k_lit_cert_guard.none ..) fun r1 m1 h1' => ?_
    obtain ⟨x1, a1, hrun1, hC1, c1, hg1, hd1, hxv1⟩ :=
      litCertGuardC hX hkp hcrf h1' hC hc hpwlt hdh hbh hHS hC' hpx hCr
    have hCr1 := hkp.call (im_mem _ rfl) h1' hCr
    have hrun1' : (litCertGuard fe hyps (decE c) (decI (rdW (m.arr64 IW) po))).run a =
        .ok (x1, a1) := hrun1
    refine ⟨_, _, hrun1', ?_⟩
    rw [checkStrCertsE.k_lit_cert_guard.eq_2]
    refine RefE.retIf (decW0B_false hd1) (fun hb => by rw [← hd1.1] at hb; simpa using hb)
      (fun _ => ⟨hC1, c1, hg1, by simp [decW0B], hCr1⟩) fun z1 hx1 => ?_
    have hg' : ConLeche.strCertGuard env HS C px = true := by rw [← hxv1, hx1]
    -- the applied proof
    rw [rdW_iw_grow hg1 hpo, rdW_iw_grow hg1 (by omega : q.toNat < iwTop m), rq0,
      rdW_iw_grow hg1 (by omega : (q + 1).toNat < iwTop m), rq1,
      rdW_iw_grow hg1 (by omega : (q + 2).toNat < iwTop m), rq2]
    refine RefE.bindLift (fun _ => checkStrCertsE.k_str_cert_applied.none ..) fun r2 m2 h2' => ?_
    rw [checkStrCertsE.k_str_cert_applied.arm1]
    have hdh1 : decHL m1 ho.toNat hl.toNat = some hyps := by rw [decHL_grow hg1 hbh]; exact hdh
    obtain ⟨x2, a2, hrun2, hS2, hg2, hl2, rfl⟩ :=
      (strCertApplied_ref (vis := vis) (fe := fe) hX.toStrStmtsProg (rdW (m.arr64 IW) po) v ho hl
        hyps) k m1 a1 r2 m2 ⟨hC1.stage, hpwlt, hdh1, Nat.le_trans hbh hg1.iw⟩ h2'
    have hCr2 := hkp.call (im_mem _ rfl) h2' hCr1
    rw [hv] at hrun2
    obtain ⟨hck2, hx2, hp2, hap⟩ := ConRon.Bridge.AM.of_run (P := fun t => t = a1) rfl hrun2
      (ConRon.Bridge.strCertApplied_spec a1 _ vars hyps px HS hC1.check
        (ConRon.Bridge.denote_ext hpx c1.ext) (ConRon.Bridge.denoteEList_ext c1.ext _ _ hHS))
    have c2 : CoreStep env fe a1 a2 := ⟨hck2, hx2, hp2⟩
    have hC2 := StageC.of_core hC1 hS2 (callW_leafFrame hcl (leaf_mem _ (by decide)) h2') c2
    have c02 := c1.trans c2
    have hG2 : IWGrow m m2 := hg1.trans hg2
    have hwsA : ConLeche.Expr.WScoped 4 (ConLeche.strCertApplied px vars HS) :=
      ConLeche.Cached.strCertApplied_wscoped hwh hg'
    refine ⟨_, _, hrun2, ?_⟩
    -- the type
    refine RefE.bindCall (fun _ => checkStrCertsE.k_infer_type_core.eq_1 ..)
      (fun hcE _ h5 => hcE.inferTypeCore k hk' hC2.stageT 4 (r2.headD 0) hl2 _ h5)
      (fun b h5 => hq.inferTypeCore_sim k hk' hC2.stageT 4 (r2.headD 0) hl2 b.1 b.2 h5)
      fun r5 m5 x5 a5 h5 hrun5 ⟨hT5, hg5, hl5, hx5⟩ => ?_
    rw [checkStrCertsE.k_infer_type_core.arm1]
    subst hx5
    obtain ⟨hck5, hx5', hp5, tpx, htp5, hwstp, -⟩ := infer_check henv hC2.check hap hwsA hrun5
    have c5 : CoreStep env fe a2 a5 := ⟨hck5, hx5', hp5⟩
    have hC5 := L.Ind.StageC.of_T hT5 hck5
    have c05 := c02.trans c5
    have hG5 : IWGrow m m5 := hG2.trans hg5
    have hCr5 := hkp.call (im_mem _ rfl) (callW_of_callE h5) hCr2
    -- the comparison with the conclusion
    rw [rdW_iw_grow hG5 (by omega : (q + 3).toNat < iwTop m), rq3]
    refine RefE.bindCall (fun _ => checkStrCertsE.k_is_def_eq_core.eq_1 ..)
      (fun hcE _ h7 => hcE.isDefEqCore k hk' hC5.stageT 4 (r5.headD 0) c hl5 hc _ h7)
      (fun b h7 => hq.isDefEqCore_sim k hk' hC5.stageT 4 (r5.headD 0) c hl5 hc b.1 b.2 h7)
      fun r7 m7 x7 a7 h7 hrun7 ⟨hT7, hg7, hd7⟩ => ?_
    have hCr7 := hkp.call (im_mem _ rfl) (callW_of_callE h7) hCr5
    obtain ⟨hck7, hx7', hp7, -⟩ := defeq_check henv hC5.check htp5
      (ConRon.Bridge.denote_ext hC' c05.ext) hwstp (ConLeche.Expr.WScoped.of_wscopedB hwc) hrun7
    have c7 : CoreStep env fe a5 a7 := ⟨hck7, hx7', hp7⟩
    have hC7 := L.Ind.StageC.of_T hT7 hck7
    have c07 := c05.trans c7
    have hG7 : IWGrow m m7 := hG5.trans hg7
    rw [checkStrCertsE.k_is_def_eq_core.eq_2]
    refine RefE.retIf (fun z7 => hd7 ▸ L.Arena.decBool_false_of z7)
      (fun hb => by simpa [← hd7, decBool] using hb)
      (fun _ => ⟨hC7, c07, hG7, by simp [decW0B], hCr7⟩) fun z7 _ => ?_
    have hdr1 : decHL m7 (po + 1).toNat (pl - 1).toNat = some pfs := by
      rw [decHL_grow hG7 (by rw [hpo1, hpl1]; omega)]; exact hdrest
    refine (ih xrest pfs pxs (so + 1) (sl - 1) (po + 1) (pl - 1) k hk' m7 a7 hC7 hCr7
      (PtrsL.grow (fun _ _ _ _ h hg => h.grow hg) hrest hG7) hdr1
      (by rw [hpo1, hpl1]; have := hG7.iw; omega)
      (ConRon.Bridge.Core.denoteStmts_ext c07.ext _ _ hxr)
      (ConRon.Bridge.denoteEList_ext c07.ext _ _ hpxs)
      (fun q hq => hwq q (List.mem_cons_of_mem _ hq))).mono ?_
    exact fun _ _ _ hR => ⟨hR.stage, c07.trans hR.core, hG7.trans hR.grow, hR.res, hR.cr⟩

end certs

/-- `RefE.retIf` against the twin's `if !b then pure y else T`. -/
theorem RefE.retIfNot {α β : Type} {G : Prop} {a : AState} {R : α → β → AState → Prop}
    {c : Prop} [Decidable c] {b : Bool} {v : α} {y : β} {rest : Except Err α} {T : AM β}
    (hcb : c → b = false) (hbc : b = false → c) (hv : c → R v y a)
    (h : ¬ c → b = true → RefE G rest T a R) :
    RefE G (if c then .ok v else rest) (if (!b) = true then pure y else T) a R := by
  by_cases hc : c
  · rw [ite_eq_left hc, hcb hc]
    simp only [Bool.not_false, ite_true]
    exact RefE.ret rfl (hv hc)
  · have hb : b = true := by cases hb : b; exact absurd (hbc hb) hc; rfl
    rw [ite_eq_right hc, hb]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    exact h hc hb

section certsAt
variable {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv} {env : ConLeche.Env}
  {p : Prog}

/-- **`check_str_certs_at` refines `checkStrCertsAt` under `StageC`, both outcomes** (con-ron's
`checkStrCertsAt_bridge`, which takes the variant's guard `true` for the pins' scope): the type
pins (`ctp_ref`), the stored `List.utf8Encode` (`utf8EncodeStored_ref`) against the variant's pin
at depth 0, the proofs copied (`er_to_iw`) and checked (`cs_ref`). -/
theorem strCertsAt_ref (hX : StrCertProg p) (hq : KnotStageProg p) (hcl : LeafClosed p)
    (hkp : CrKeep p) (hcrf : L.Ind.CrfF p) (henv : ConLeche.EnvWF env)
    {stmts : List (Nat × List EIdx × EIdx)} {so sl ps : Word}
    {ip : INatOpPinSet} {psP : ConLeche.NatOpPinSet} {k : Nat}
    (hk : k ≤ 2 ^ 62) {m : Mem} {a : AState} (hC : StageC dn vis fe env m a)
    (hCr : L.Stubs.CrOK m) (hst : PtrsL Stmt4At m so.toNat sl.toNat stmts)
    (hsd : ConRon.Bridge.Core.denoteStmts a.store stmts = some ConLeche.strCertStmts)
    (hP : PinSetR m ps ip) (hps : PinSetDenote a.store ip psP)
    (hpg : ConLeche.strPinGuard env psP = true) :
    RefE (CoreStubsE p) (checkStrCertsAtE p k m vis so sl ps) (checkStrCertsAt V fe stmts ip) a
      (fun v x a' => DmPost dn vis fe env m a v.1 v.2 x a') := by
  cases k with
  | zero => rw [checkStrCertsAtE.eq_1]; exact RefE.of_cls0 (by simp)
  | succ k =>
  have hk' : k ≤ 2 ^ 62 := by omega
  obtain ⟨htc, hpc⟩ := ConRon.Bridge.strPinGuard_closed hpg
  rw [checkStrCertsAtE.arm1]
  simp only [erRd_foldN]
  simp only [checkStrCertsAt]
  -- the type pins
  refine RefE.bindE (fun _ => checkStrCertsAtE.k_check_type_pins.eq_1 ..) id
    (ctp_ref hX.toDmProg8 hq hcl hkp henv ip.stringTypePins _ _ _ k hk' m a hC hCr
      (PinSetR.strTypePins hP hC.stage.iw) hps.stringTypePins htc)
    fun ⟨r1, m1⟩ x1 a1 _ hR1 => ?_
  rw [checkStrCertsAtE.k_check_type_pins.eq_2]
  refine RefE.retIfNot (fun z1 => decW0B_false hR1.res (by simpa using z1))
    (fun hb => by rw [← hR1.res.1] at hb; simpa using hb)
    (fun _ => ⟨hR1.stage, hR1.core, hR1.grow, by simp [decW0B], hR1.cr⟩) fun z1 _ => ?_
  have hC1 := hR1.stage
  -- the stored `List.utf8Encode`
  refine RefE.bindLift (fun _ => checkStrCertsAtE.k_utf8_encode_stored.none ..)
    fun r2 m2 h2 => ?_
  rw [checkStrCertsAtE.k_utf8_encode_stored.arm1]
  simp only [erRd_foldN]
  obtain ⟨x2, a2, hrun2, hS2, hg2, hl2, rfl⟩ :=
    (utf8EncodeStored_ref (vis := vis) (fe := fe) hX) k m1 a1 r2 m2 hC1.stage h2
  have hCr2 := hkp.call (im_mem _ rfl) h2 hR1.cr
  obtain ⟨hck2, hx2, hp2, hue⟩ := ConRon.Bridge.AM.of_run (P := fun t => t = a1) rfl hrun2
    (ConRon.Bridge.Core.utf8EncodeStored_spec a1 hC1.check)
  have c2 : CoreStep env fe a1 a2 := ⟨hck2, hx2, hp2⟩
  have hC2 := StageC.of_core hC1 hS2 (callW_leafFrame hcl (leaf_mem _ (by decide)) h2) c2
  have c02 := hR1.core.trans c2
  have hG2 : IWGrow m m2 := hR1.grow.trans hg2
  refine ⟨_, _, hrun2, ?_⟩
  -- against the variant's pin
  have hP2 := PinSetR.grow hP hG2
  have hps2 := (ConRon.Bridge.PinsDenote.mono c02.ext [ip] [psP] ⟨hps, trivial⟩).1
  rw [PinSetR.strPin hP2 hC2.stage.iw]
  rw [show isDefEqCore V fe checkFuel 0 (decI (r2.headD 0)) ip.stringPin =
    isDefEqCore V fe checkFuel 0 (decI (r2.headD 0)) (decI ip.stringPin.word.toUInt64) by
      rw [decI_word]]
  refine RefE.bindCall (fun _ => checkStrCertsAtE.k_is_def_eq_core.eq_1 ..)
    (fun hcE _ h3 => hcE.isDefEqCore k hk' hC2.stageT 0 (r2.headD 0) ip.stringPin.word.toUInt64
      hl2 (L.Arena.idx_word_lt32 _) _ h3)
    (fun b h3 => hq.isDefEqCore_sim k hk' hC2.stageT 0 (r2.headD 0) ip.stringPin.word.toUInt64
      hl2 (L.Arena.idx_word_lt32 _) b.1 b.2 h3)
    fun r3 m3 x3 a3 h3 hrun3 ⟨hT3, hg3, hd3⟩ => ?_
  have hCr3 := hkp.call (im_mem _ rfl) (callW_of_callE h3) hCr2
  obtain ⟨hck3, hx3, hp3, -⟩ := defeq_check henv hC2.check hue
    (by rw [decI_word]; exact hps2.stringPin)
    (ConLeche.Expr.WScoped.of_not_hasFvar (ConLeche.Cached.utf8EncodeStored_hasFvar henv))
    (ConLeche.Expr.WScoped.of_not_hasFvar hpc) hrun3
  have c3 : CoreStep env fe a2 a3 := ⟨hck3, hx3, hp3⟩
  have hC3 := L.Ind.StageC.of_T hT3 hck3
  have c03 := c02.trans c3
  have hG3 : IWGrow m m3 := hG2.trans hg3
  rw [checkStrCertsAtE.k_is_def_eq_core.eq_2]
  refine RefE.retIfNot (fun z3 => hd3 ▸ L.Arena.decBool_false_of z3)
    (fun hb => by simpa [← hd3, decBool] using hb)
    (fun _ => ⟨hC3, c03, hG3, by simp [decW0B], hCr3⟩) fun z3 _ => ?_
  -- the proofs, copied and checked
  have hP3 := PinSetR.grow hP hG3
  refine RefE.onlySim (fun _ => checkStrCertsAtE.k_er_to_iw.none ..) (fun _ _ h => h)
    fun r4 m4 h4 => ?_
  rw [checkStrCertsAtE.k_er_to_iw.arm1]
  obtain ⟨hS4, hg4, hd4, ht4, -⟩ := erToIwW_stage h4 hC3.stage
    (sliceR_hslice (PinSetR.strProofs hP3 hC3.stage.iw) hC3.stage.iw)
  have hfr4 := erToIwW_iwFr h4
  have hC4 := StageC.of_core hC3 hS4 (hfr4.mono (fun b hb => by
    simp only [List.mem_singleton] at hb; subst hb; exact iw_mem_leafA) (fun x hx => by
    simp only [List.mem_singleton] at hx; subst hx; exact c200_mem_leafC)) (CoreStep.refl hC3.check)
  have hCr4 := CrOK.frame hCr3 hfr4 (by decide) (by decide)
  have hG4 : IWGrow m m4 := hG3.trans hg4
  refine (cs_ref hX hq hcl hkp hcrf henv stmts _ ip.stringProofs _ so sl (r4.headD 0)
    (r4.tail.headD 0) k hk' m4 a3 hC4 hCr4 (PtrsL.grow (fun _ _ _ _ h hg => h.grow hg) hst hG4)
    hd4 (by omega) (ConRon.Bridge.Core.denoteStmts_ext c03.ext _ _ hsd)
    (ConRon.Bridge.denoteEList_ext c03.ext _ _ hps.stringProofs)
    ConLeche.strCertStmts_wscopedB).mono ?_
  exact fun _ _ _ hR => ⟨hR.stage, c03.trans hR.core, hG4.trans hR.grow, hR.res, hR.cr⟩

end certsAt

/-! ## The variant loop and the gate -/

section loop
variable {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv} {env : ConLeche.Env}
  {p : Prog}

/-- **`check_str_cert_loop` refines `checkStrCertLoop` under `StageC`, both outcomes** (con-ron's
`checkStrCertLoop_bridge`): the variant's guards (`strPinGuardC`), on `true` its attempt
(`strCertsAt_ref`); every other outcome moves on to the next variant; no variant left is the twin's
`fail`. -/
theorem csl_ref (hX : StrCertProg p) (hq : KnotStageProg p) (hcl : LeafClosed p) (hkp : CrKeep p)
    (hcrf : L.Ind.CrfF p) (henv : ConLeche.EnvWF env) {stmts : List (Nat × List EIdx × EIdx)}
    {so sl : Word} :
    ∀ (ips : List INatOpPinSet) (psPs : List ConLeche.NatOpPinSet) (po pl : Word) (k : Nat),
      k ≤ 2 ^ 62 → ∀ (m : Mem) (a : AState), StageC dn vis fe env m a → L.Stubs.CrOK m →
      PinsIW m po.toNat pl.toNat ips → PinsDenote a.store ips psPs →
      PtrsL Stmt4At m so.toNat sl.toNat stmts →
      ConRon.Bridge.Core.denoteStmts a.store stmts = some ConLeche.strCertStmts →
      RefE (CoreStubsE p) (checkStrCertLoopE p k m vis so sl po pl)
        (checkStrCertLoop V fe stmts ips) a
        (fun w _ a' => StrPinPost dn vis fe env m a w.2 a') := by
  intro ips
  induction ips with
  | nil =>
    intro psPs po pl k hk m a hC _ hI hpd _ _
    have hpl : pl = 0 := UInt64.toNat_inj.mp (by have := hI.2.1; simpa using this)
    cases k with
    | zero => rw [checkStrCertLoopE.eq_1]; exact RefE.of_cls0 (by simp)
    | succ k =>
      rw [checkStrCertLoopE.abort1 p k m vis so sl po pl hpl]
      exact fun _ => ErrClaim.fail _ (.notImplemented _) rfl
  | cons ip rest ih =>
    intro psPs po pl k hk m a hC hCr hI hpd hst hsd
    cases psPs with
    | nil => exact hpd.elim
    | cons psP restP =>
    obtain ⟨hq0, hrestP⟩ := hpd
    cases k with
    | zero => rw [checkStrCertLoopE.eq_1]; exact RefE.of_cls0 (by simp)
    | succ k =>
    have hk' : k ≤ 2 ^ 62 := by omega
    have hS := hC.stage
    obtain ⟨hb, hl, hj⟩ := hI
    have hpl0 : pl ≠ 0 := fun e => by rw [e] at hl; simp at hl
    rw [checkStrCertLoopE.arm1 p k m vis so sl po pl hpl0]
    have hlt : iwTop m < 2 ^ 64 := UInt64.toNat_lt _
    obtain ⟨ps, hps, hP⟩ := hj 0 (by simp)
    replace hP : PinSetR m ps ip := by simpa using hP
    have hpsw : rdW (m.arr64 IW) po = ps := rdW_iw_of (by simpa using hps) rfl
    have hlpos : 0 < pl.toNat :=
      Nat.pos_of_ne_zero (fun e' => hpl0 (UInt64.toNat_inj.mp (by simpa using e')))
    have hpo1 : (po + 1).toNat = po.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    have hpl1 : (pl - 1).toNat = pl.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp
    have hrestI : ∀ m2, IWGrow m m2 → PinsIW m2 (po + 1).toNat (pl - 1).toNat rest := by
      intro m2 hg
      have h0 : PinsIW m (po + 1).toNat (pl - 1).toNat rest := by
        rw [hpo1, hpl1]
        refine ⟨by simp at hl; omega, by simp at hl; omega, fun j hj' => ?_⟩
        obtain ⟨ps2, hp2, hP2⟩ := hj (j + 1) (by simpa using hj')
        exact ⟨ps2, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hp2, by simpa using hP2⟩
      exact h0.grow hg
    rw [hpsw]
    -- the next variant, from a state a declined variant left
    have next : ∀ (m2 : Mem) (a2 : AState), StageC dn vis fe env m2 a2 → L.Stubs.CrOK m2 →
        IWGrow m m2 → CoreStep env fe a a2 →
        RefE (CoreStubsE p) (checkStrCertLoopE.j1 p k vis so sl po pl m2)
          (checkStrCertLoop V fe stmts rest) a2
          (fun w _ a' => StrPinPost dn vis fe env m a w.2 a') := by
      intro m2 a2 hC2 hCr2 hG2 c02
      rw [checkStrCertLoopE.j1.arm1]
      exact (ih restP (po + 1) (pl - 1) k hk' m2 a2 hC2 hCr2 (hrestI m2 hG2)
        (ConRon.Bridge.PinsDenote.mono c02.ext _ _ hrestP)
        (PtrsL.grow (fun _ _ _ _ h hg => h.grow hg) hst hG2)
        (ConRon.Bridge.Core.denoteStmts_ext c02.ext _ _ hsd)).mono
        fun _ _ _ hR => ⟨hR.stage, hG2.trans hR.grow, c02.trans hR.step, hR.cr⟩
    -- the variant's guards
    refine RefE.onlySim (fun _ => checkStrCertLoopE.k_str_pin_guard.none ..) (fun _ _ h => h)
      fun r1 m1 h1 => ?_
    obtain ⟨x1, a1, hrun1, hC1, c1, hg1, hd1, hx1v⟩ :=
      strPinGuardC hX hcl hkp hcrf h1 hC hCr hst hsd hP hq0
    have hCr1 := hkp.call (im_mem _ rfl) h1 hCr
    refine RefE.bind_right hrun1 ?_
    by_cases z1 : r1.headD 0 = 0
    · rw [checkStrCertLoopE.k_str_pin_guard.arm2 _ _ _ _ _ _ _ _ _ _ z1, decW0B_false hd1 z1]
      exact RefE.ite_neg (by simp) (next m1 a1 hC1 hCr1 hg1 c1)
    rw [checkStrCertLoopE.k_str_pin_guard.arm1 _ _ _ _ _ _ _ _ _ _ z1]
    have hx1 := decW0B_true hd1 z1
    rw [hx1]
    refine RefE.ite_pos rfl ?_
    -- the attempt
    have h3R := strCertsAt_ref hX hq hcl hkp hcrf henv hk' hC1 hCr1
      (PtrsL.grow (fun _ _ _ _ h hg => h.grow hg) hst hg1)
      (ConRon.Bridge.Core.denoteStmts_ext c1.ext _ _ hsd) (PinSetR.grow hP hg1)
      (ConRon.Bridge.PinsDenote.mono c1.ext [ip] [psP] ⟨hq0, trivial⟩).1 (by rw [← hx1v, hx1])
    refine RefE.bindE (fun _ => checkStrCertLoopE.k_check_str_certs_at.none ..) id h3R
      fun ⟨r3, m3⟩ x3 a3 _ hR3 => ?_
    by_cases z3 : r3 ≠ 0
    · rw [checkStrCertLoopE.k_check_str_certs_at.arm1 _ _ _ _ _ _ _ _ _ z3,
        decW0B_true hR3.res (by simpa using z3)]
      exact RefE.ite_pos rfl (RefE.ret rfl ⟨hR3.stage, hg1.trans hR3.grow, c1.trans hR3.core,
        hR3.cr⟩)
    have z3' : r3 = 0 := by simpa using z3
    rw [checkStrCertLoopE.k_check_str_certs_at.arm2 _ _ _ _ _ _ _ _ _ z3',
      decW0B_false hR3.res (by simpa using z3')]
    exact RefE.ite_neg (by simp) (next m3 a3 hR3.stage hR3.cr (hg1.trans hR3.grow)
      (c1.trans hR3.core))

end loop

/-- **The UTF-8 certificates' gate's program facts** beyond the knot's, the leaves' and the
memo's: the lookups (`StrCertProg`), the byte array literal's support (`ByteGuardProg`), the
verdict closure's (`nv`, for the gate's model). -/
structure CscpProg (p : Prog) : Prop extends StrCertProg p where
  bg : ByteGuardProg p
  nv : closedNV p _root_.L.Checker.nvFns = true

section gate
variable {dn : NIdx → Option ConLeche.Name} {p : Prog}

/-- **`check_str_cert_pin`'s model refines `checkStrCertPin` under `StageC`, both outcomes**
(con-ron's `checkStrCertPin_bridge`): the certificates' environment (`strCertEnvGuardC`; its
`false` the twin's `notImplemented` decline), the statements (`strCertStmts_ref`), the variant
loop (`csl_ref`). -/
theorem cscpE_ref (hX : CscpProg p) (hq : KnotStageProg p) (hcl : LeafClosed p) (hkp : CrKeep p)
    (hcrf : L.Ind.CrfF p) {n : Nat} (hn : n ≤ 2 ^ 62) {pins : List INatOpPinSet}
    {pinsP : List ConLeche.NatOpPinSet} {m : Mem} {a : AState} {vis po pl : Word} {fe : IFEnv}
    {env : ConLeche.Env} (hC : StageC dn vis fe env m a) (henv : ConLeche.EnvWF env)
    (hCr : L.Stubs.CrOK m) (hI : PinsIW m po.toNat pl.toNat pins)
    (hPD : PinsDenote a.store pins pinsP) :
    RefE (CoreStubsE p) (checkStrCertPinE p n m po pl vis) (checkStrCertPin V pins fe) a
      (fun v _ a' => StrPinPost dn vis fe env m a v.2 a') := by
  have hS := hX.toStrCertProg
  cases n with
  | zero => rw [checkStrCertPinE.eq_1]; exact RefE.of_cls0 (by simp)
  | succ n =>
  have hn' : n ≤ 2 ^ 62 := by omega
  rw [checkStrCertPinE.arm1]
  simp only [checkStrCertPin]
  -- the certificates' environment
  refine RefE.bindLift (fun _ => checkStrCertPinE.k_str_cert_env_guard.none ..)
    fun r1 m1 h1 => ?_
  obtain ⟨x1, a1, hrun1, hC1, c1, hg1, hd1, -⟩ := strCertEnvGuardC hS hX.bg hcl h1 hC
  have hCr1 := hkp.call (im_mem _ rfl) h1 hCr
  refine ⟨_, _, hrun1, ?_⟩
  by_cases z1 : r1.headD 0 = 0
  · rw [checkStrCertPinE.k_str_cert_env_guard.abort1 _ _ _ _ _ _ _ z1, decW0B_false hd1 z1]
    simp only [Bool.not_false, ite_true]
    exact fun _ => ErrClaim.fail _ (.notImplemented _) rfl
  rw [checkStrCertPinE.k_str_cert_env_guard.arm1 _ _ _ _ _ _ _ z1, decW0B_true hd1 z1]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  -- the statements
  refine RefE.bindLift (fun _ => checkStrCertPinE.k_str_cert_stmts.none ..) fun r2 m2 h2 => ?_
  obtain ⟨x2, a2, hrun2, hS2, hg2, hd2⟩ :=
    (strCertStmts_ref (vis := vis) (fe := fe) hS.toStrStmtsProg) n m1 a1 r2 m2 hC1.stage h2
  have hCr2 := hkp.call (im_mem _ rfl) h2 hCr1
  obtain ⟨hck2, hx2, hp2, hsd⟩ := ConRon.Bridge.AM.of_run (P := fun t => t = a1) rfl hrun2
    (ConRon.Bridge.Core.strCertStmts_spec a1 hC1.check)
  have c2 : CoreStep env fe a1 a2 := ⟨hck2, hx2, hp2⟩
  have hC2 := StageC.of_core hC1 hS2 (callW_leafFrame hcl (leaf_mem _ (by decide)) h2) c2
  have c02 := c1.trans c2
  have hG2 : IWGrow m m2 := hg1.trans hg2
  refine ⟨_, _, hrun2, ?_⟩
  rw [checkStrCertPinE.k_str_cert_stmts.arm1]
  -- the variant loop
  have hL := csl_ref hS hq hcl hkp hcrf henv pins pinsP po pl n hn' m2 a2 hC2 hCr2 (hI.grow hG2)
    (ConRon.Bridge.PinsDenote.mono c02.ext _ _ hPD) hd2 hsd
  rcases e : checkStrCertLoopE p n m2 vis (r2.headD 0) (r2.tail.headD 0) po pl with err | ⟨w, m3⟩
  · rw [checkStrCertPinE.k_check_str_cert_loop.eq_1]
    rw [e] at hL
    exact hL
  · rw [checkStrCertPinE.k_check_str_cert_loop.arm1]
    rw [e] at hL
    obtain ⟨y, a3, hr, hR⟩ := hL
    exact ⟨y, a3, hr, hR.stage, hG2.trans hR.grow, c02.trans hR.step, hR.cr⟩

/-- **`cscp_ref : CscpSpec p dn`**: the call `check_str_cert_pin` through its model
(`checkStrCertPin_specE`, `cscpE_ref`), the contract `str_gate_before`'s refinement (`sgb_ref`)
rests on. -/
theorem cscp_ref (hX : CscpProg p) (hq : KnotStageProg p) (hcl : LeafClosed p) (hkp : CrKeep p)
    (hcrf : L.Ind.CrfF p) : CscpSpec p dn := by
  intro n hn pins pinsP m a vis po pl fe env hC henv hCr hI hPD
  have hS := hX.toStrCertProg
  exact (RefE.ofCallE (s₀ := ⟨m, Locals.init []⟩)
    (checkStrCertPin_specE p hS.lIwAlloc hS.lErCopy hS.lErToIw hS.lCheckStrCertPin
      hS.lCheckStrCertLoop hS.lCheckStrCertsAt hS.lCheckTypePins hS.lCheckStrCerts n _ po pl vis)
    (fun _ => hX.nv) (cscpE_ref hX hq hcl hkp hcrf hn hC henv hCr hI hPD)).mono
    fun _ _ _ ⟨_, hs', _, hR⟩ => hs' ▸ hR

end gate

end L.Ind
