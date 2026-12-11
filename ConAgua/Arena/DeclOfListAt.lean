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
  · rw [if_pos z1] at hw
    simp only [Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hx1 : x1 = false := by rw [← hd1.1, z1]; rfl
    refine ⟨false, a1, ?_, hS1, hg1, by simp [decW0B]⟩
    simp only [StateT.run_bind, hrun1, L.Arena.except_ok_bind, hx1, Bool.not_false, ↓reduceIte]
    rfl
  rw [if_neg z1] at hw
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

end env

end L.Ind
