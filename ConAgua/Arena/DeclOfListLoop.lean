module

public import ConAgua.Arena.DeclStrCertT
public import ConAgua.Verdict.DivModPinE
public import ConAgua.Arena.IndRealCrF
import ConAgua.Arena.DeclDivGateT1
import ConAgua.Arena.DeclDivGateT2
import ConAgua.Arena.RefWalk
import ConAgua.Arena.StageC
import ConAgua.Checker.NoVerdictTree
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import ConAgua.L.WordOff
import ConAgua.Census.Attr
public import ConRon.Bridge.Checker.OfList
import all ConAgua.Arena.DeclArmsStr

@[expose] public section

/-!
# The `String.ofList`/`Char.ofNat` certificates' variant loop under `StageC` (lane `ronsync17`,
helper `ronsync17-oflist2`)

`check_of_list_loop` and what it reaches: the variant's slices (`of_list_proofs_of`,
`of_list_type_pins_of`), its proofs substituted (`of_list_proofs_at`), the guards
(`of_list_pin_guard_go`, `of_list_pin_guard`), the attempt (`check_of_list_certs_at`,
`check_tele_certs`, `tele_applied`), mirroring the `Nat.div` family's (`DeclDivGateT2.lean`,
`Verdict/DivModPinE.lean`) and con-ron's `Bridge/Checker/OfList.lean`. The certificates' guard
`lit_cert_guard` is the UTF-8 certificates' (`LitCertGuardC`, proved with their gate).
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

/-- The lookups of the variant loop. -/
structure OfListLoopProg (p : Prog) : Prop extends StrCertProg p where
  lOfListProofsOf : p.lookup "of_list_proofs_of" = some ofListProofsOfL
  lOfListTypePinsOf : p.lookup "of_list_type_pins_of" = some ofListTypePinsOfL
  lTeleApplied : p.lookup "tele_applied" = some teleAppliedL
  lCheckTeleCerts : p.lookup "check_tele_certs" = some checkTeleCertsL
  lOfListProofsAt : p.lookup "of_list_proofs_at" = some ofListProofsAtL
  lCheckOfListCertsAt : p.lookup "check_of_list_certs_at" = some checkOfListCertsAtL
  lOfListPinGuardGo : p.lookup "of_list_pin_guard_go" = some ofListPinGuardGoL
  lOfListPinGuard : p.lookup "of_list_pin_guard" = some ofListPinGuardL
  lCheckOfListLoop : p.lookup "check_of_list_loop" = some checkOfListLoopL

/-- **The contract of `lit_cert_guard`** (the UTF-8 certificates' guard, `litCertGuardC`): under
`StageC`, at the hypotheses of the `IW` slice `(o, l)`, the conclusion and the proof denoted,
`lit_cert_guard(vis, o, l, concl, proof)` is the twin's `litCertGuard`, a core step. -/
def LitCertGuardC (p : Prog) : Prop :=
  ∀ {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv} {env : ConLeche.Env}
    {o l concl proof : Word} {hyps : List EIdx} {hs : List ConLeche.Expr} {C P : ConLeche.Expr}
    {k : Nat} {m m' : Mem} {a : AState} {r : List Word},
    callW p k "lit_cert_guard" [vis, o, l, concl, proof] m = some (r, m') →
    StageC dn vis fe env m a → decHL m o.toNat l.toNat = some hyps → o.toNat + l.toNat ≤ iwTop m →
    H concl → H proof → Frontend.denoteEList a.store hyps = some hs →
    denoteE a.store (decE concl) = some C → denoteE a.store (decE proof) = some P →
    L.Stubs.CrOK m →
    ∃ x a', (litCertGuard fe hyps (decE concl) (decE proof)).run a = .ok (x, a') ∧
      StageC dn vis fe env m' a' ∧ CoreStep env fe a a' ∧ IWGrow m m' ∧ decW0B m' r x

/-! ## The models -/

l_model teleApplied_specW (p : Prog) (hp : p.lookup "tele_applied" = some teleAppliedL)
  fns [hp ↦ teleAppliedW list]
  specs [callW_spec p n "intern_fvar", callW_spec p n "mk_app", callW_spec p n "tele_applied"]
  grind [arena_grind] bind ntBW

l_model ofListProofsOf_specW (p : Prog) (hp : p.lookup "of_list_proofs_of" = some ofListProofsOfL)
  fns [hp ↦ ofListProofsOfW list]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, evalE_tld, tld, evalE_tagE, evalE_idxAE, evalE_idxGE]
  bind ntBW

l_model ofListTypePinsOf_specW (p : Prog)
  (hp : p.lookup "of_list_type_pins_of" = some ofListTypePinsOfL)
  fns [hp ↦ ofListTypePinsOfW list]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, evalE_tld, tld, evalE_tagE, evalE_idxAE, evalE_idxGE]
  bind ntBW

l_model ofListProofsAt_specW (p : Prog) (hp : p.lookup "of_list_proofs_at" = some ofListProofsAtL)
  fns [hp ↦ ofListProofsAtW list]
  specs [callW_spec p n "iw_alloc", callW_spec p n "subst_const_all"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, evalE_tld, tld, evalE_tagE, evalE_idxAE, evalE_idxGE]
  bind ntBW

l_model ofListPinGuardGo_specW (p : Prog)
  (hp : p.lookup "of_list_pin_guard_go" = some ofListPinGuardGoL)
  fns [hp ↦ ofListPinGuardGoW list]
  specs [callW_spec p n "lit_cert_guard", callW_spec p n "of_list_pin_guard_go"]
  grind [arena_grind] bind ntBW

l_model ofListPinGuard_specW (p : Prog) (hp : p.lookup "of_list_pin_guard" = some ofListPinGuardL)
  fns [hp ↦ ofListPinGuardW list]
  specs [callW_spec p n "of_list_pin_guard_go", callW_spec p n "of_list_type_pins_of",
    callW_spec p n "type_pins_guard", callW_spec p n "ground_guards"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, evalE_tld, tld, evalE_tagE, evalE_idxAE, evalE_idxGE]
  bind ntBW

l_model checkTeleCerts_specE (p : Prog) (hf : p.lookup "check_tele_certs" = some checkTeleCertsL)
  fns [hf ↦ checkTeleCertsE]
  specs [callW_spec p n "lit_cert_guard", callW_spec p n "tele_applied"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  heartbeats 400000 unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

l_model checkOfListCertsAt_specE (p : Prog)
  (hf : p.lookup "check_of_list_certs_at" = some checkOfListCertsAtL)
  (ht : p.lookup "check_type_pins" = some checkTypePinsL)
  (hc : p.lookup "check_tele_certs" = some checkTeleCertsL)
  fns [hf ↦ checkOfListCertsAtE]
  specs [callW_spec p n "of_list_type_pins_of", checkTypePins_specE p ht n,
    callW_spec p n "utf8_encode_stored", checkTeleCerts_specE p hc n]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specT, ld64_rdW_specE, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  heartbeats 400000 unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

l_model checkOfListLoop_specE (p : Prog) (hl : p.lookup "check_of_list_loop" = some checkOfListLoopL)
  (hf : p.lookup "check_of_list_certs_at" = some checkOfListCertsAtL)
  (ht : p.lookup "check_type_pins" = some checkTypePinsL)
  (hc : p.lookup "check_tele_certs" = some checkTeleCertsL)
  fns [hl ↦ checkOfListLoopE]
  specs [callW_spec p n "of_list_proofs_of", callW_spec p n "of_list_proofs_at",
    callW_spec p n "of_list_pin_guard", checkOfListCertsAt_specE p hf ht hc n]
  grind [arena_grind] extra [ld64_rdW_specE] unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

#print teleAppliedW
#print ofListProofsOfW
#print ofListProofsAtW
#print ofListPinGuardW
#print checkTeleCertsE
#print checkOfListCertsAtE
#print checkOfListLoopE

section loop
variable {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv} {env : ConLeche.Env}
  {p : Prog}

/-- **`check_of_list_loop` refines `checkOfListLoop` under `StageC`, both outcomes** (con-ron's
`checkOfListLoop_bridge`): per variant its proofs substituted (`of_list_proofs_at`), the guard
(`of_list_pin_guard`), on `true` the attempt (`check_of_list_certs_at`); a declined variant moves
on; no variant left is the twin's `fail`. -/
@[refines ConRon.Arena.checkOfListLoop]
theorem colLoop_ref (hX : OfListLoopProg p) (hlg : LitCertGuardC p) (hq : KnotStageProg p)
    (hcl : LeafClosed p) (hkp : CrKeep p) (hcrf : L.Ind.CrfF p) (hsA : SubstCAll p vis fe)
    (henv : ConLeche.EnvWF env) (c v iso so sl : Word) (hc : H c) (hv : H v) {nm : ConLeche.Name}
    {vE : ConLeche.Expr} (hvf : vE.hasFvar = false) (ss : List (List EIdx × EIdx)) :
    ∀ (ips : List INatOpPinSet) (psPs : List ConLeche.NatOpPinSet) (vo vl : Word) (k : Nat),
      k ≤ 2 ^ 62 → ∀ (m : Mem) (a : AState),
      StageC dn vis fe env m a → L.Stubs.CrOK m → PinsIW m vo.toNat vl.toNat ips →
      PinsDenote a.store ips psPs → denoteN a.store.ns (decI c) = some nm →
      denoteE a.store (decE v) = some vE →
      ((iso != 0) = true ↔ nm = ConLeche.stringOfListName) →
      StmtL m so.toNat sl.toNat ss →
      ConRon.Bridge.StmtsDenote a.store ss (ConLeche.ofListCertStmtsAt nm vE) →
      RefE (CoreStubsE p) (callE p k "check_of_list_loop" [vis, c, v, iso, so, sl, vo, vl] m)
        (checkOfListLoop V fe (decI c) (decE v) (iso != 0) ss ips) a
        (fun w _ a' => PinPost dn vis fe env m a w.2 a') := by
  sorry

end loop

end L.Ind
