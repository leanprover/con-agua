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

end L.Ind
