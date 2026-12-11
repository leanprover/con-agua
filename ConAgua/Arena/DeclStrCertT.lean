module

public import ConAgua.Arena.DeclStrStmts
public import ConAgua.Arena.DeclDivGateT2
public import ConAgua.Arena.DeclStrGateT
import ConAgua.Arena.DeclDivGateT1
import ConAgua.Arena.DeclNatGate
import ConAgua.Arena.DeclNatGateSpec
import ConAgua.Arena.RecCheckSpec.ErToIwWStage
import ConAgua.Arena.DeclDivModSpec.DivModTypePins
import ConAgua.Arena.DeclDivModSpec.Cons
import ConAgua.Arena.IndInstallSpec.DomsW
import ConAgua.Arena.IndRealMemoCrT
import ConAgua.Arena.IndRealWalkT
import ConAgua.Arena.RefWalk
import ConAgua.Arena.StageC
import ConAgua.Arena.StrLitCv
import ConAgua.Checker.NoVerdictTree
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import ConAgua.L.WordOff
import ConAgua.Census.Attr
public import ConRon.Bridge.Checker.StrCert
import all ConRon.Bridge.Checker.StrCert
import all ConAgua.Arena.DeclArmsStr

@[expose] public section

/-!
# The UTF-8 certificates' gate under `StageC` (lane `ronsync17`, helper `ronsync17-str2`)

`check_str_cert_pin` and what it reaches beyond the statements (`DeclStrStmts.lean`): the
certificates' environment (`str_cert_env_guard`), the guards (`lit_cert_guard`,
`str_pin_guard_go`, `str_pin_guard`), one variant's attempt (`check_str_certs`,
`check_str_certs_at`), the variant loop (`check_str_cert_loop`) and the gate, mirroring the
`Nat.div` family's (`DeclDivGateT1.lean`, `DeclDivGateT2.lean`, `Verdict/DivModPinE.lean`) and
con-ron's `Bridge/Checker/StrCert.lean`. The result is `cscp_ref : CscpSpec p dn`, the contract
`str_gate_before`'s refinement (`sgb_ref`) rests on.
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

/-! ## The models -/

l_model namesStored_specW (p : Prog) (hp : p.lookup "names_stored" = some namesStoredL)
  fns [hp ↦ namesStoredW list]
  specs [callW_spec p n "env_find", callW_spec p n "names_stored"]
  grind [arena_grind] bind ntBW

l_model charOfNatEnvNames_specW (p : Prog)
    (hp : p.lookup "char_of_nat_env_names" = some charOfNatEnvNamesL)
  fns [hp ↦ charOfNatEnvNamesW list]
  specs [callW_spec p n "pin_at"]
  grind [arena_grind] bind ntBW

l_model strCertEnvNames_specW (p : Prog) (hp : p.lookup "str_cert_env_names" = some strCertEnvNamesL)
  fns [hp ↦ strCertEnvNamesW list]
  specs [callW_spec p n "pin_at", callW_spec p n "iw_alloc", callW_spec p n "char_of_nat_env_names"]
  grind [arena_grind] bind ntBW

l_model defnLpFree_specW (p : Prog) (hp : p.lookup "defn_lp_free" = some defnLpFreeL)
  fns [hp ↦ defnLpFreeW list]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, ld64_rdW_specT, evalE_tld, tld, evalE_tagE, evalE_idxAE, evalE_idxGE]

l_model isValidUTF8TyOk_specW (p : Prog) (hp : p.lookup "is_valid_utf8_ty_ok" = some isValidUTF8TyOkL)
  fns [hp ↦ isValidUTF8TyOkW list]
  specs [callW_spec p n "pin_at", callW_spec p n "const_e", callW_spec p n "pin_word",
    callW_spec p n "intern_sort", callW_spec p n "mk_forall", callW_spec p n "str_cv"]
  grind [arena_grind] bind ntBW

l_model strCertEnvGuard_specW (p : Prog) (hp : p.lookup "str_cert_env_guard" = some strCertEnvGuardL)
  fns [hp ↦ strCertEnvGuardW list]
  specs [callW_spec p n "byte_lit_supported", callW_spec p n "str_cert_env_names",
    callW_spec p n "names_stored", callW_spec p n "pin_at", callW_spec p n "env_find",
    callW_spec p n "defn_lp_free", callW_spec p n "is_valid_utf8_ty_ok"]
  grind [arena_grind] bind ntBW

l_model defnValue_specW (p : Prog) (hp : p.lookup "defn_value" = some defnValueL)
  fns [hp ↦ defnValueW list]
  specs [callW_spec p n "env_find"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, ld64_rdW_specT, evalE_tld, tld, evalE_tagE, evalE_idxAE, evalE_idxGE]

l_model utf8EncodeStored_specW (p : Prog)
    (hp : p.lookup "utf8_encode_stored" = some utf8EncodeStoredL)
  fns [hp ↦ utf8EncodeStoredW list]
  specs [callW_spec p n "pin_at", callW_spec p n "defn_value", callW_spec p n "pin_word",
    callW_spec p n "intern_sort"]
  grind [arena_grind] bind ntBW

l_model litCertGuard_specW (p : Prog) (hp : p.lookup "lit_cert_guard" = some litCertGuardL)
  fns [hp ↦ litCertGuardW list]
  specs [callW_spec p n "ground_guards", callW_spec p n "consts_resolve_all",
    callW_spec p n "consts_resolve_ffast"]
  grind [arena_grind] bind ntBW

l_model strPinGuardGo_specW (p : Prog) (hp : p.lookup "str_pin_guard_go" = some strPinGuardGoL)
  fns [hp ↦ strPinGuardGoW list]
  specs [callW_spec p n "lit_cert_guard", callW_spec p n "str_pin_guard_go"]
  grind [arena_grind] bind ntBW

l_model strPinGuard_specW (p : Prog) (ha : p.lookup "iw_alloc" = some iwAlloc)
    (hc : p.lookup "er_copy" = some erCopy) (he : p.lookup "er_to_iw" = some erToIw)
    (hp : p.lookup "str_pin_guard" = some strPinGuardL)
  fns [hp ↦ strPinGuardW list]
  specs [erToIw_specW p ha hc he n, callW_spec p n "str_pin_guard_go",
    callW_spec p n "type_pins_guard", callW_spec p n "ground_guards"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, ld64_rdW_specT, evalE_tld, tld, evalE_tagE, evalE_idxAE, evalE_idxGE]
  bind ntBW

l_model checkStrCerts_specE (p : Prog) (hf : p.lookup "check_str_certs" = some checkStrCertsL)
  fns [hf ↦ checkStrCertsE]
  specs [callW_spec p n "lit_cert_guard", callW_spec p n "str_cert_applied"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  heartbeats 400000 unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

l_model checkStrCertsAt_specE (p : Prog) (ha : p.lookup "iw_alloc" = some iwAlloc)
    (hc : p.lookup "er_copy" = some erCopy) (he : p.lookup "er_to_iw" = some erToIw)
    (hf : p.lookup "check_str_certs_at" = some checkStrCertsAtL)
    (ht : p.lookup "check_type_pins" = some checkTypePinsL)
    (hs : p.lookup "check_str_certs" = some checkStrCertsL)
  fns [hf ↦ checkStrCertsAtE]
  specs [checkTypePins_specE p ht n, callW_spec p n "utf8_encode_stored", erToIw_specW p ha hc he n,
    checkStrCerts_specE p hs n]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, ld64_rdW_specT, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  heartbeats 400000 unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

l_model checkStrCertLoop_specE (p : Prog) (ha : p.lookup "iw_alloc" = some iwAlloc)
    (hc : p.lookup "er_copy" = some erCopy) (he : p.lookup "er_to_iw" = some erToIw)
    (hl : p.lookup "check_str_cert_loop" = some checkStrCertLoopL)
    (hf : p.lookup "check_str_certs_at" = some checkStrCertsAtL)
    (ht : p.lookup "check_type_pins" = some checkTypePinsL)
    (hs : p.lookup "check_str_certs" = some checkStrCertsL)
  fns [hl ↦ checkStrCertLoopE]
  specs [callW_spec p n "str_pin_guard", checkStrCertsAt_specE p ha hc he hf ht hs n]
  grind [arena_grind] extra [ld64_rdW_specE] unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

l_model checkStrCertPin_specE (p : Prog) (ha : p.lookup "iw_alloc" = some iwAlloc)
    (hc : p.lookup "er_copy" = some erCopy) (he : p.lookup "er_to_iw" = some erToIw)
    (hq : p.lookup "check_str_cert_pin" = some checkStrCertPinL)
    (hl : p.lookup "check_str_cert_loop" = some checkStrCertLoopL)
    (hf : p.lookup "check_str_certs_at" = some checkStrCertsAtL)
    (ht : p.lookup "check_type_pins" = some checkTypePinsL)
    (hs : p.lookup "check_str_certs" = some checkStrCertsL)
  fns [hq ↦ checkStrCertPinE]
  specs [callW_spec p n "str_cert_env_guard", callW_spec p n "str_cert_stmts",
    checkStrCertLoop_specE p ha hc he hl hf ht hs n]
  grind [arena_grind] extra [ld64_rdW_specE] unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-! ## The program facts -/

/-- **The lookups of the UTF-8 certificates' gate**: the statements' builders, the `Nat.div`
family's gate (the guards and the attempt it shares), and the gate's own functions. -/
structure StrCertProg (p : Prog) : Prop extends StrStmtsProg p, DmProg8 p where
  lNamesStored : p.lookup "names_stored" = some namesStoredL
  lCharOfNatEnvNames : p.lookup "char_of_nat_env_names" = some charOfNatEnvNamesL
  lStrCertEnvNames : p.lookup "str_cert_env_names" = some strCertEnvNamesL
  lDefnLpFree : p.lookup "defn_lp_free" = some defnLpFreeL
  lIsValidUTF8TyOk : p.lookup "is_valid_utf8_ty_ok" = some isValidUTF8TyOkL
  lStrCertEnvGuard : p.lookup "str_cert_env_guard" = some strCertEnvGuardL
  lDefnValue : p.lookup "defn_value" = some defnValueL
  lUtf8EncodeStored : p.lookup "utf8_encode_stored" = some utf8EncodeStoredL
  lLitCertGuard : p.lookup "lit_cert_guard" = some litCertGuardL
  lStrPinGuardGo : p.lookup "str_pin_guard_go" = some strPinGuardGoL
  lStrPinGuard : p.lookup "str_pin_guard" = some strPinGuardL
  lCheckStrCerts : p.lookup "check_str_certs" = some checkStrCertsL
  lCheckStrCertsAt : p.lookup "check_str_certs_at" = some checkStrCertsAtL
  lCheckStrCertLoop : p.lookup "check_str_cert_loop" = some checkStrCertLoopL
  lCheckStrCertPin : p.lookup "check_str_cert_pin" = some checkStrCertPinL
  lStrCv : p.lookup "str_cv" = some strCvL

section env
variable {vis : Word} {fe : IFEnv} {p : Prog}

/-- `pin_at(i)` leaves the memory alone and reads the twin's pin. -/
theorem pinAtCallS (hpa : p.lookup "pin_at" = some pinAtL) {a : AState} {i : Word} {n : Nat}
    {m m' : Mem} {r : List Word} (hP : PinsR m a.pins) (h : callW p n "pin_at" [i] m = some (r, m')) :
    m' = m ∧ H (r.headD 0) ∧ (pinAt i.toNat).run a = .ok (decI (r.headD 0), a) := by
  obtain ⟨s1, hs1, hm1, -, hl1, hrun1⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (pinAt_refines p hpa n _ a hP i) h
  exact ⟨by rw [← hs1, hm1], hl1, hrun1⟩

/-- **`names_stored(vis, o, l)` is the twin's `namesStored fe ns`** for the names `ns` of the `IW`
slice `(o, l)`; a read. -/
@[refines ConRon.Arena.namesStored]
theorem namesStored_call (hX : StrCertProg p) {m : Mem} (hE : EnvR m vis fe)
    (hsz : (m.arr64 IW).size < 2 ^ 64) :
    ∀ (ns : List NIdx) (o l : Word) (k : Nat) (r : List Word) (m' : Mem),
      decHL m o.toNat l.toNat = some ns →
      callW p k "names_stored" [vis, o, l] m = some (r, m') →
      m' = m ∧ r.headD 0 = if namesStored fe ns then 1 else 0 := by
  intro ns
  induction ns with
  | nil =>
    intro o l k r m' hd hc
    have hl : l = 0 := UInt64.toNat_inj.mp (by have := decHL_length m hd; simp at this ⊢; omega)
    cases k with
    | zero => rw [callW_zero] at hc; cases hc
    | succ k =>
    have hw := callW_model (M := fun mm => namesStoredW p (k + 1) mm vis o l)
      (namesStored_specW p hX.lNamesStored (k + 1) · vis o l) hc
    simp only [namesStoredW, hl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    simp [namesStored]
  | cons nm ns ih =>
    intro o l k r m' hd hc
    obtain ⟨hl0, hwlt, rfl, hrest⟩ := decHL_cons_iw hsz hd
    cases k with
    | zero => rw [callW_zero] at hc; cases hc
    | succ k =>
    have hw := callW_model (M := fun mm => namesStoredW p (k + 1) mm vis o l)
      (namesStored_specW p hX.lNamesStored (k + 1) · vis o l) hc
    simp only [namesStoredW, hl0, ↓reduceIte] at hw
    obtain ⟨r1, m1, h1, hw⟩ := ntBW_some hw
    obtain ⟨e1, hfd⟩ := envFind_call hX.toMasterProg _ hwlt hE h1
    subst m1
    cases hf : fe.find? (decI (rdW (m.arr64 IW) o)) with
    | none =>
      rw [hf] at hfd
      have hz : r1.headD 0 = 0 := hfd
      simp only [hz, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      simp [namesStored, hf]
    | some ci =>
      rw [hf] at hfd
      have hz : r1.headD 0 ≠ 0 := by rw [hfd.1]; decide
      simp only [hz, ↓reduceIte] at hw
      obtain ⟨r2, m2, h2, hw⟩ := ntBW_some hw
      simp only [Option.some.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      obtain ⟨rfl, hr2⟩ := ih (o + 1) (l - 1) k r2 m2 hrest h2
      refine ⟨rfl, ?_⟩
      rw [List.headD_cons, hr2]
      simp [namesStored, hf]

/-- The names' slice of `str_cert_env_names`. -/
def decNames (m : Mem) (r : List Word) (ns : List NIdx) : Prop :=
  decHL m (r.headD 0).toNat (r.tail.headD 0).toNat = some ns ∧
    (r.headD 0).toNat + (r.tail.headD 0).toNat ≤ iwTop m

/-- **`str_cert_env_names()` refines `strCertEnvNames`**: the seven pinned names, a fresh `IW`
slice (`char_of_nat_env_names` writes the last four). -/
@[refines ConRon.Arena.strCertEnvNames ConRon.Arena.charOfNatEnvNames]
theorem strCertEnvNames_ref (hX : StrCertProg p) :
    CallRef p "str_cert_env_names" [] (StageR vis fe) strCertEnvNames (KeepPost vis fe decNames) := by
  intro k m a r m' hS hc
  have hpa := hX.lPinAt
  have hP := hS.check.pins
  cases k with
  | zero => rw [callW_zero] at hc; cases hc
  | succ k =>
  have hw := callW_model (M := fun mm => strCertEnvNamesW p (k + 1) mm)
    (strCertEnvNames_specW p hX.lStrCertEnvNames (k + 1) ·) hc
  rw [strCertEnvNamesW.arm1] at hw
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
  have h4' := iwAlloc_fref p hX.lIwAlloc 7 k m r4 m4 hS.iw h4
  obtain ⟨r5, m5, h5, hw⟩ := ntBW_some hw
  simp only [Option.some.injEq, Prod.mk.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  -- `char_of_nat_env_names`
  cases k with
  | zero => rw [callW_zero] at h5; cases h5
  | succ k =>
  have hw5 := callW_model (M := fun mm => charOfNatEnvNamesW p (k + 1) mm (r4.headD 0 + 3))
    (charOfNatEnvNames_specW p hX.lCharOfNatEnvNames (k + 1) · (r4.headD 0 + 3)) h5
  rw [charOfNatEnvNamesW.arm1] at hw5
  have hP4 : PinsR (((m4.set64 IW (r4.headD 0) (r1.headD 0)).set64 IW (r4.headD 0 + 1)
      (r2.headD 0)).set64 IW (r4.headD 0 + 2) (r3.headD 0)) a.pins := by
    have hPa : (((m4.set64 IW (r4.headD 0) (r1.headD 0)).set64 IW (r4.headD 0 + 1)
        (r2.headD 0)).set64 IW (r4.headD 0 + 2) (r3.headD 0)).arr64 PINS = m.arr64 PINS := by
      rw [h4'.2.1]; simp only [allocMem]
      rw [Mem.arr64_set64_ne _ _ _ _ _ (by decide), Mem.arr64_set64_ne _ _ _ _ _ (by decide),
        Mem.arr64_set64_ne _ _ _ _ _ (by decide), Mem.arr64_set64_ne _ _ _ _ _ (by decide)]
    refine ⟨fun h0 => (hS.check.pins.full (by simpa only [pinW, hPa] using h0)).congr hPa⟩
  obtain ⟨r6, m6, h6, hw5⟩ := ntBW_some hw5
  obtain ⟨e6, hl6, hp6⟩ := pinAtCallS hpa hP4 h6
  subst m6
  obtain ⟨r7, m7, h7, hw5⟩ := ntBW_some hw5
  obtain ⟨e7, hl7, hp7⟩ := pinAtCallS hpa hP4 h7
  subst m7
  obtain ⟨r8, m8, h8, hw5⟩ := ntBW_some hw5
  obtain ⟨e8, hl8, hp8⟩ := pinAtCallS hpa hP4 h8
  subst m8
  obtain ⟨r9, m9, h9, hw5⟩ := ntBW_some hw5
  obtain ⟨e9, hl9, hp9⟩ := pinAtCallS hpa hP4 h9
  subst m9
  simp only [Option.some.injEq, Prod.mk.injEq] at hw5
  obtain ⟨-, rfl⟩ := hw5
  have hR := recPost_alloc (ws := [r1.headD 0, r2.headD 0, r3.headD 0, r6.headD 0, r7.headD 0,
    r8.headD 0, r9.headD 0]) rfl hS.iw h4'
  have e : (((((((m4.set64 IW (r4.headD 0) (r1.headD 0)).set64 IW (r4.headD 0 + 1)
      (r2.headD 0)).set64 IW (r4.headD 0 + 2) (r3.headD 0)).set64 IW (r4.headD 0 + 3)
      (r6.headD 0)).set64 IW (r4.headD 0 + 3 + 1) (r7.headD 0)).set64 IW (r4.headD 0 + 3 + 2)
      (r8.headD 0)).set64 IW (r4.headD 0 + 3 + 3) (r9.headD 0)) =
      wrIW m4 (r4.headD 0) [r1.headD 0, r2.headD 0, r3.headD 0, r6.headD 0, r7.headD 0,
        r8.headD 0, r9.headD 0] := by
    simp only [wrIW, UInt64.add_assoc, UInt64.reduceAdd]
  rw [e]
  have hA := WordsAt.of_post hR
  have hH := allH_cons hl1 (allH_cons hl2 (allH_cons hl3 (allH_cons hl6 (allH_cons hl7
    (allH_cons hl8 (allH_cons hl9 allH_nil))))))
  refine ⟨[decI (r1.headD 0), decI (r2.headD 0), decI (r3.headD 0), decI (r6.headD 0),
    decI (r7.headD 0), decI (r8.headD 0), decI (r9.headD 0)], a, ?_, hR.2.1.2 _ _ _ hS, hR.2.1.1, ?_⟩
  · have q1 : (pinAt 15).run a = .ok (decI (r1.headD 0), a) := hp1
    have q2 : (pinAt 21).run a = .ok (decI (r2.headD 0), a) := hp2
    have q3 : (pinAt 22).run a = .ok (decI (r3.headD 0), a) := hp3
    have q6 : (pinAt 20).run a = .ok (decI (r6.headD 0), a) := hp6
    have q7 : (pinAt 0).run a = .ok (decI (r7.headD 0), a) := hp7
    have q8 : (pinAt 29).run a = .ok (decI (r8.headD 0), a) := hp8
    have q9 : (pinAt 30).run a = .ok (decI (r9.headD 0), a) := hp9
    simp only [strCertEnvNames, charOfNatEnvNames, natAddName_eq, natDivName_eq, natModName_eq,
      natBleName_eq, pinEq, PIN_EQ, boolName, pinBool, PIN_BOOL, boolTrueName, pinBoolTrue,
      PIN_BOOL_TRUE, StateT.run_bind, q1, q2, q3, q6, q7, q8, q9, L.Arena.except_ok_bind,
      StateT.run_pure]
    rfl
  · have h7 := hA.dec (κ := .name) hH 0 7 (by simp)
    simp only [Nat.add_zero, List.drop_zero, List.take_succ_cons, List.take_zero, List.map_cons,
      List.map_nil] at h7
    have hA1 := hA.1
    simp only [List.length_cons, List.length_nil] at hA1
    simp only [decNames, List.headD_cons, List.tail_cons]
    rw [show (7 : Word).toNat = 7 from rfl]
    exact ⟨h7, hA1⟩

/-- **`defn_lp_free(found, q)` is the twin's `defnLpFree`** of `env_find`'s answer; a read. -/
@[refines ConRon.Arena.defnLpFree]
theorem defnLpFree_call (hX : StrCertProg p) {n : Nat} {m m' : Mem} {found q : Word}
    {oc : Option IConstantInfo} {r : List Word} (hd : decFd m [found, q] oc)
    (h : callW p n "defn_lp_free" [found, q] m = some (r, m')) :
    m' = m ∧ r.headD 0 = if defnLpFree oc then 1 else 0 := by
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (defnLpFree_specW p hX.lDefnLpFree n _ found q) h
  generalize s'.mem = m' at hW ⊢
  simp only [defnLpFreeW, erRd_foldN] at hW
  cases oc with
  | none =>
    have h0 : found = 0 := hd
    simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    simp [defnLpFree]
  | some ci =>
    obtain ⟨h1, hci⟩ := hd
    simp only [List.headD_cons, List.tail_cons] at h1 hci
    simp only [h1, show (1 : Word) ≠ 0 by decide, ↓reduceIte] at hW
    rcases decCI_defn_cases hci with ⟨cv, v, hint, rfl, hk, hcv⟩ | ⟨w, hw, hne, hnot⟩
    · simp only [(erRd_of_erecP hk).1, ne_eq, not_true_eq_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hW
      obtain ⟨rfl, rfl⟩ := hW
      obtain ⟨-, -, -, hlen, -⟩ := decCV_rd_ci (erRdOK m) hcv
      refine ⟨rfl, ?_⟩
      simp only [defnLpFree, List.headD_cons]
      by_cases hz : erRd m (q + (CI.cv + CV.lpsLen)) = 0
      · rw [hz] at hlen
        simp [hz, List.length_eq_zero_iff.mp (by simpa using hlen)]
      · have : cv.levelParams ≠ [] := fun e => hz (UInt64.toNat_inj.mp (by rw [← hlen, e]; rfl))
        simp [hz, List.isEmpty_iff, this]
    · simp only [(erRd_of_erecP hw).1, ne_eq, hne, not_false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hW
      obtain ⟨rfl, rfl⟩ := hW
      refine ⟨rfl, ?_⟩
      cases ci with
      | defnInfo cv v hint => exact absurd rfl (hnot cv v hint)
      | _ => rfl

/-- `defn_value`'s answer: the hit flag and the value word. -/
def decDV (r : List Word) : Option EIdx → Prop
  | none => r.headD 0 = 0
  | some v => r.headD 0 = 1 ∧ H (r.tail.headD 0) ∧ decI (r.tail.headD 0) = v

/-- **`defn_value(vis, c)` is the twin's `defnValue fe c`**; a read. -/
@[refines ConRon.Arena.defnValue]
theorem defnValue_call (hX : StrCertProg p) {n : Nat} {m m' : Mem} {c : Word} (hc : H c)
    {r : List Word} (hE : EnvR m vis fe) (h : callW p n "defn_value" [vis, c] m = some (r, m')) :
    m' = m ∧ decDV r (defnValue fe (decI c)) := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  have hw := callW_model (M := fun mm => defnValueW p (n + 1) mm vis c)
    (defnValue_specW p hX.lDefnValue (n + 1) · vis c) h
  simp only [defnValueW] at hw
  cases h1 : callW p n "env_find" [c, vis] m with
  | none => rw [h1] at hw; simp [defnValueW.k_env_find] at hw
  | some q1 =>
  obtain ⟨r1, m1⟩ := q1
  rw [h1] at hw
  obtain ⟨e1, hfd⟩ := envFind_call hX.toMasterProg c hc hE h1
  subst m1
  simp only [defnValueW.k_env_find, erRd_foldN] at hw
  unfold defnValue
  cases hf : fe.find? (decI c) with
  | none =>
    rw [hf] at hfd
    have hz : r1.headD 0 = 0 := hfd
    simp only [hz, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨rfl, rfl⟩
  | some ci =>
    rw [hf] at hfd
    obtain ⟨h1', hci⟩ := hfd
    simp only [h1', show (1 : Word) ≠ 0 by decide, ↓reduceIte] at hw
    rcases decCI_defn_cases hci with ⟨cv, v, hint, rfl, hk, -⟩ | ⟨w, hw', hne, hnot⟩
    · simp only [(erRd_of_erecP hk).1, ne_eq, not_true_eq_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      obtain ⟨wv, -, hk5, hwl, hwd⟩ := decCI_defn_val hci
      have e5 : erRd m (r1.tail.headD 0 + CI.defnValue) = wv := (erRdOK m).at _ rfl hk5
      refine ⟨rfl, rfl, ?_, ?_⟩
      · show H (erRd m (r1.tail.headD 0 + CI.defnValue)); rw [e5]; exact hwl
      · show decI (erRd m (r1.tail.headD 0 + CI.defnValue)) = v; rw [e5]; exact hwd
    · simp only [(erRd_of_erecP hw').1, ne_eq, hne, not_false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      refine ⟨rfl, ?_⟩
      cases ci with
      | defnInfo cv v hint => exact absurd rfl (hnot cv v hint)
      | _ => rfl

/-- **`utf8_encode_stored(vis)` refines `utf8EncodeStored`**: the stored value of
`List.utf8Encode`, `Sort 0` where it is not a stored definition. -/
@[refines ConRon.Arena.utf8EncodeStored]
theorem utf8EncodeStored_ref (hX : StrCertProg p) :
    CallRef p "utf8_encode_stored" [vis] (StageR vis fe) (utf8EncodeStored fe)
      (KeepPost vis fe decW0E) := by
  have hM := hX.toMasterProg
  refine CallRef.of_sim (M := fun j mm => utf8EncodeStoredW p (j + 1) mm vis)
    (fun j s₀ => utf8EncodeStored_specW p hX.lUtf8EncodeStored (j + 1) s₀ vis) fun j m s hS => ?_
  rw [utf8EncodeStoredW.arm1]; unfold utf8EncodeStored
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 53 pinListUtf8Encode rfl).simG hS (.refl m))
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  intro rf mf e
  obtain ⟨r2, m2, h2, e⟩ := ntBW_some e
  obtain ⟨e2, hdv⟩ := defnValue_call hX hl1 hS1.check.env h2
  subst m2
  cases hv : defnValue fe (decI (r1.headD 0)) with
  | some v =>
    rw [hv] at hdv
    obtain ⟨h1, hw, rfl⟩ := hdv
    simp only [h1, ne_eq, show (1 : Word) ≠ 0 by decide, not_false_eq_true, ↓reduceIte,
      Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨_, a1, rfl, hS1, hg1, hw, rfl⟩
  | none =>
    rw [hv] at hdv
    simp only [decDV] at hdv
    simp only [hdv, ne_eq, not_true_eq_false, ↓reduceIte] at e
    dsimp only
    unfold zeroLevel
    have hsim : Sim (ntBW (callW p j "pin_word" [53] m1) fun ρ₃ μ₃ =>
        ntBW (callW p j "intern_sort" [ρ₃.headD 0] μ₃) fun ρ₄ μ₄ => some ([ρ₄.headD 0], μ₄))
        (do let z ← pinZeroLevel; internE (.sort z)) a1 (KG vis fe m decW0E) :=
      Sim.ntB ((pinWord53_ref p hM.lPinWord).simG hS1 hg1) fun r3 _ m3 a3 ⟨hS3, hg3, hl3, hx3⟩ => by
        subst hx3
        exact Sim.ntRet ((internSort_ref hM (r3.headD 0) hl3).simG hS3 hg3) fun _ _ _ _ _ h => h
    exact hsim rf mf e

/-- **`is_valid_utf8_ty_ok(found, q)` refines `isValidUTF8TyOk`** of `env_find`'s answer: the
expected type `ByteArray → Prop` interned first, then the stored record's level parameters and
type compared. -/
@[refines ConRon.Arena.isValidUTF8TyOk]
theorem isValidUTF8TyOk_ref (hX : StrCertProg p) (found q : Word) (oc : Option IConstantInfo) :
    CallRef p "is_valid_utf8_ty_ok" [found, q] (fun m a => StageR vis fe m a ∧ decFd m [found, q] oc)
      (isValidUTF8TyOk oc) (KeepPost vis fe decW0B) := by
  have hM := hX.toMasterProg
  refine CallRef.of_sim (M := fun j mm => isValidUTF8TyOkW p (j + 1) mm found q)
    (fun j s₀ => isValidUTF8TyOk_specW p hX.lIsValidUTF8TyOk (j + 1) s₀ found q)
    fun j m s ⟨hS, hd⟩ => ?_
  rw [isValidUTF8TyOkW.arm1]; unfold isValidUTF8TyOk zeroLevel
  refine Sim.ntB ((pinSlot_ref p hM.lPinAt 54 pinByteArray rfl).simG hS (.refl m))
    fun r1 _ m1 a1 ⟨hS1, hg1, hl1, rfl⟩ => ?_
  refine Sim.ntB ((constE_ref hM (r1.headD 0)).simG ⟨hS1, hl1⟩ hg1)
    fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
  refine Sim.ntB ((pinWord53_ref p hM.lPinWord).simG hS2 hg2)
    fun r3 _ m3 a3 ⟨hS3, hg3, hl3, rfl⟩ => ?_
  refine Sim.ntB ((internSort_ref hM (r3.headD 0) hl3).simG hS3 hg3)
    fun r4 _ m4 a4 ⟨hS4, hg4, hl4, rfl⟩ => ?_
  refine Sim.ntB ((mkForall_ref hM (r2.headD 0) (r4.headD 0)).simG hS4 hg4)
    fun r5 _ m5 a5 ⟨hS5, hg5, hl5, rfl⟩ => ?_
  intro rf mf e
  cases oc with
  | none =>
    have h0 : found = 0 := hd
    simp only [h0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨false, a5, rfl, hS5, hg5, by simp [decW0B]⟩
  | some ci =>
    obtain ⟨h1, hci⟩ := hd
    simp only [List.headD_cons, List.tail_cons] at h1 hci
    simp only [h1, show (1 : Word) ≠ 0 by decide, ↓reduceIte] at e
    obtain ⟨r6, m6, h6, e⟩ := ntBW_some e
    obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m5, Locals.init []⟩)
      (strCv_spec p hX.lStrCv j _ q) h6
    simp only [strCvW, Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, hm6⟩ := hW
    rw [← hm6] at e
    have hci5 := ArrExt.decCI (hg5.ext) hci
    obtain ⟨-, -, -, hlen, hhw, hty⟩ := decCV_rd_ci (erRdOK m5) (decCI_cv hci5)
    simp only [erRd_foldN, List.tail_cons, List.headD_cons] at e
    have hb : lpFreeTyIs (some ci) (decI (r5.headD 0)) =
        decide (erRd m5 (q + (CI.cv + CV.lpsLen)) = 0 ∧
          erRd m5 (q + (CI.cv + CV.type)) = r5.headD 0) := by
      simp only [lpFreeTyIs, hty, decI_beq _ _ hhw hl5]
      have : ci.toConstantVal.levelParams.isEmpty =
          decide (erRd m5 (q + (CI.cv + CV.lpsLen)) = 0) := by
        rcases hl : ci.toConstantVal.levelParams with _ | ⟨x, xs⟩
        · rw [hl] at hlen
          simp only [List.isEmpty_nil]
          exact (decide_eq_true (UInt64.toNat_inj.mp (by rw [← hlen]; rfl))).symm
        · rw [hl] at hlen
          simp only [List.isEmpty_cons]
          refine (decide_eq_false fun h0 => ?_).symm
          rw [h0] at hlen; simp at hlen
      rw [this]
      by_cases c1 : erRd m5 (q + (CI.cv + CV.lpsLen)) = 0 <;>
        by_cases c2 : erRd m5 (q + (CI.cv + CV.type)) = r5.headD 0 <;> simp [c1, c2]
    refine ⟨_, a5, rfl, ?_⟩
    rw [hb]
    by_cases c : erRd m5 (q + (CI.cv + CV.lpsLen)) = 0 ∧ erRd m5 (q + (CI.cv + CV.type)) = r5.headD 0
    · simp only [c, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact ⟨hS5, hg5, by simp [decW0B, c]⟩
    · simp only [c, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨hS5, hg5, ?_⟩
      rw [decide_eq_false c]; exact ⟨rfl, by decide⟩

end env

end L.Ind
