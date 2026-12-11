module

public import ConAgua.Arena.DeclStrCertT
public import ConAgua.Verdict.DivModPinE
public import ConAgua.Arena.IndRealCrF
public import ConAgua.Arena.DeclDivModSpec.DivModTypePins
import ConAgua.Arena.ErecVocab
import ConAgua.Arena.DeclNatGate
import ConAgua.Arena.IndInstallSpec.DomsW
import ConAgua.Arena.IndPosSpec.DpGoW
import ConAgua.Arena.DeclByteEqs
import ConAgua.Arena.DeclDivModSpec.Cons
import ConAgua.Arena.DeclDivModSpec.CertTwoEqs
import ConAgua.Arena.DeclDivModSpec.DmCgW
import ConAgua.Arena.DeclDivModSpec.BoolCtorTyped
import ConAgua.Arena.IndT.Lift
import ConAgua.Arena.BasisBlockC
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
import ConRon.Bridge.Checker.Base
import ConRon.Bridge.Checker.StrCertStmts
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

/-! ## The variant's slices -/

/-- `EREC⦃r + x⦄` inside a variant's 54-word record is the tier-0 word. -/
theorem PinSetR.rdL {m : Mem} {r : Word} {ip : INatOpPinSet} (h : PinSetR m r ip) (hI : IWOK m)
    {x : Word} (hx : x.toNat < 54) : erRd m (r + x) = rdW (m.arr64 EREC) (r + x) := by
  have hb := h.1; have ht := erTop_lt m
  exact erRd_lo hI (by rw [UInt64.toNat_add]; omega)

/-- **The variant's certificate proofs of `c`** (`ofListProofsOf`): the `EREC` slice at words
`44`, `45` (`String.ofList`) or `46`, `47` (`Char.ofNat`). -/
theorem PinSetR.ofListProofs {m : Mem} {r : Word} {ip : INatOpPinSet} (h : PinSetR m r ip)
    (b : Bool) : L.Rom.SliceR m (rdW (m.arr64 EREC) (r + if b then 44 else 46))
      (rdW (m.arr64 EREC) (r + if b then 45 else 47)) (ofListProofsOf ip b) := by
  obtain ⟨-, -, -, -, -, hc, -⟩ := h
  cases b with
  | true =>
    have := hc 1 (by decide)
    unfold L.Rom.HdrR at this
    have e1 : r + 24 + 8 + 2 * UInt64.ofNat (5 + 1) = r + 44 := by
      rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
    have e2 : r + 24 + 9 + 2 * UInt64.ofNat (5 + 1) = r + 45 := by
      rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
    rw [e1, e2] at this
    exact this
  | false =>
    have := hc 2 (by decide)
    unfold L.Rom.HdrR at this
    have e1 : r + 24 + 8 + 2 * UInt64.ofNat (5 + 2) = r + 46 := by
      rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
    have e2 : r + 24 + 9 + 2 * UInt64.ofNat (5 + 2) = r + 47 := by
      rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
    rw [e1, e2] at this
    exact this

/-- **The variant's type pins of `c`** (`ofListTypePinsOf`): words `50`, `51` or `52`, `53`. -/
theorem PinSetR.ofListTypePins {m : Mem} {r : Word} {ip : INatOpPinSet} (h : PinSetR m r ip)
    (b : Bool) : L.Rom.TPinsR m (rdW (m.arr64 EREC) (r + if b then 50 else 52))
      (rdW (m.arr64 EREC) (r + if b then 51 else 53)) (ofListTypePinsOf ip b) := by
  obtain ⟨-, -, -, -, -, -, ht⟩ := h
  cases b with
  | true =>
    have := ht 1 (by decide)
    unfold L.Rom.THdrR at this
    have e1 : r + 14 + 24 + 2 * UInt64.ofNat (5 + 1) = r + 50 := by
      rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
    have e2 : r + 14 + 25 + 2 * UInt64.ofNat (5 + 1) = r + 51 := by
      rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
    rw [e1, e2] at this
    exact this
  | false =>
    have := ht 2 (by decide)
    unfold L.Rom.THdrR at this
    have e1 : r + 14 + 24 + 2 * UInt64.ofNat (5 + 2) = r + 52 := by
      rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
    have e2 : r + 14 + 25 + 2 * UInt64.ofNat (5 + 2) = r + 53 := by
      rw [UInt64.add_assoc, UInt64.add_assoc]; rfl
    rw [e1, e2] at this
    exact this

/-- **`String.ofList`'s pin of the variant**: word `41`. -/
theorem PinSetR.ofListPin {m : Mem} {r : Word} {ip : INatOpPinSet} (h : PinSetR m r ip) :
    rdW (m.arr64 EREC) (r + 41) = ip.ofListPin.word.toUInt64 := by
  obtain ⟨-, -, -, -, hp, -, -⟩ := h
  have := hp.2.2 1 (by simp [L.Rom.litPinsOf])
  have e : r + 40 + UInt64.ofNat 1 = r + 41 := by rw [UInt64.add_assoc]; rfl
  rw [e] at this
  exact this

section slices
variable {p : Prog}

/-- **`of_list_proofs_of(ps, isOfList)` reads `ofListProofsOf`**: the variant's `EREC` slice, the
memory unchanged. -/
theorem ofListProofsOf_call (hX : OfListLoopProg p) {k : Nat} {m m' : Mem} {r : List Word}
    {ps iso : Word} {ip : INatOpPinSet} (hP : PinSetR m ps ip) (hI : IWOK m)
    (h : callW p k "of_list_proofs_of" [ps, iso] m = some (r, m')) :
    m' = m ∧ L.Rom.SliceR m (r.headD 0) (r.tail.headD 0) (ofListProofsOf ip (iso != 0)) := by
  cases k with
  | zero => rw [callW_zero] at h; cases h
  | succ k =>
  have hw := callW_model (M := fun mm => ofListProofsOfW mm ps iso)
    (ofListProofsOf_specW p hX.lOfListProofsOf (k + 1) · ps iso) h
  simp only [ofListProofsOfW, erRd_foldN] at hw
  by_cases hi : iso = 0
  · rw [ite_eq_right (by simpa using hi), Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    refine ⟨rfl, ?_⟩
    simp only [List.headD_cons, List.tail_cons, PinSetR.rdL hP hI (x := 46) (by decide),
      PinSetR.rdL hP hI (x := 47) (by decide)]
    have := PinSetR.ofListProofs hP false
    simpa [hi] using this
  · rw [ite_eq_left hi, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    refine ⟨rfl, ?_⟩
    simp only [List.headD_cons, List.tail_cons, PinSetR.rdL hP hI (x := 44) (by decide),
      PinSetR.rdL hP hI (x := 45) (by decide)]
    have hb : (iso != 0) = true := by simpa using hi
    rw [hb]; exact PinSetR.ofListProofs hP true

/-- **`of_list_type_pins_of(ps, isOfList)` reads `ofListTypePinsOf`.** -/
theorem ofListTypePinsOf_call (hX : OfListLoopProg p) {k : Nat} {m m' : Mem} {r : List Word}
    {ps iso : Word} {ip : INatOpPinSet} (hP : PinSetR m ps ip) (hI : IWOK m)
    (h : callW p k "of_list_type_pins_of" [ps, iso] m = some (r, m')) :
    m' = m ∧ decTP m r (ofListTypePinsOf ip (iso != 0)) := by
  cases k with
  | zero => rw [callW_zero] at h; cases h
  | succ k =>
  have hw := callW_model (M := fun mm => ofListTypePinsOfW mm ps iso)
    (ofListTypePinsOf_specW p hX.lOfListTypePinsOf (k + 1) · ps iso) h
  simp only [ofListTypePinsOfW, erRd_foldN] at hw
  unfold decTP
  by_cases hi : iso = 0
  · rw [ite_eq_right (by simpa using hi), Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    refine ⟨rfl, ?_⟩
    simp only [List.headD_cons, List.tail_cons, PinSetR.rdL hP hI (x := 52) (by decide),
      PinSetR.rdL hP hI (x := 53) (by decide)]
    have := PinSetR.ofListTypePins hP false
    simpa [hi] using this
  · rw [ite_eq_left hi, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    refine ⟨rfl, ?_⟩
    simp only [List.headD_cons, List.tail_cons, PinSetR.rdL hP hI (x := 50) (by decide),
      PinSetR.rdL hP hI (x := 51) (by decide)]
    have hb : (iso != 0) = true := by simpa using hi
    rw [hb]; exact PinSetR.ofListTypePins hP true

end slices

/-! ## `tele_applied` -/

section tele
variable {vis : Word} {fe : IFEnv} {p : Prog}

/-- **`tele_applied(e, i, o, l)` refines `teleApplied`** for the binder types `tys` of the `IW`
slice `(o, l)`. -/
@[refines ConRon.Arena.teleApplied]
theorem teleApplied_ref (hX : OfListLoopProg p) :
    ∀ (tys : List EIdx) (e i o l : Word), CallRef p "tele_applied" [e, i, o, l]
      (fun m s => StageR vis fe m s ∧ H e ∧ decHL m o.toNat l.toNat = some tys ∧
        o.toNat + l.toNat ≤ iwTop m ∧ i.toNat + l.toNat < 2 ^ 64)
      (teleApplied (decE e) i.toNat tys) (KeepPost vis fe decW0E) := by
  have hM := hX.toMasterProg
  intro tys
  induction tys with
  | nil =>
    intro e i o l
    refine CallRef.of_sim (M := fun j mm => teleAppliedW p (j + 1) mm e i o l)
      (fun j s₀ => teleApplied_specW p hX.lTeleApplied (j + 1) s₀ e i o l)
      fun j m s ⟨hS, he, hd, _, _⟩ => ?_
    have hl : l = 0 := UInt64.toNat_inj.mp (by have := decHL_length m hd; simp at this ⊢; omega)
    simp only [teleAppliedW, hl, ↓reduceIte]
    exact Sim.ret ⟨hS, .refl m, he, rfl⟩
  | cons ty tys ih =>
    intro e i o l
    refine CallRef.of_sim (M := fun j mm => teleAppliedW p (j + 1) mm e i o l)
      (fun j s₀ => teleApplied_specW p hX.lTeleApplied (j + 1) s₀ e i o l)
      fun j m s ⟨hS, he, hd, hb, hi⟩ => ?_
    obtain ⟨hl0, hwlt, rfl, hrest⟩ := decHL_cons_iw hS.iw.iwSize hd
    simp only [teleAppliedW, hl0, ↓reduceIte]
    have hlpos : 0 < l.toNat := Nat.pos_of_ne_zero fun e => hl0 (UInt64.toNat_inj.mp (by simpa using e))
    have ho1 : (o + 1).toNat = o.toNat + 1 := by
      have := decHL_bnd m o l hd hS.iw.iwSize
      rw [UInt64.toNat_add]; simp; omega
    have hl1 : (l - 1).toNat = l.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp
    have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    simp only [teleApplied]
    refine Sim.ntB ((internFVar_ref hM i (rdW (m.arr64 IW) o) hwlt).simG hS (.refl m))
      fun r1 _ m1 a1 ⟨hS1, hg1, hl1', rfl⟩ => ?_
    refine Sim.ntB ((mkApp_ref hM e (r1.headD 0)).simG hS1 hg1)
      fun r2 _ m2 a2 ⟨hS2, hg2, hl2, rfl⟩ => ?_
    rw [← hi1]
    refine Sim.ntRet ((ih (r2.headD 0) (i + 1) (o + 1) (l - 1)).simG
      ⟨hS2, hl2, by rw [decHL_grow hg2 (by rw [ho1, hl1]; omega)]; exact hrest,
        by rw [ho1, hl1]; have := hg2.iw; omega, by rw [hi1, hl1]; omega⟩ hg2)
      fun _ _ _ _ _ h => h

end tele

/-! ## `of_list_proofs_at` -/

section proofsAt
variable {vis : Word} {fe : IFEnv} {p : Prog}

/-- `of_list_proofs_at`'s loop from proof `i` on: the substituted proofs `ys` of the rest written
at `IW[q + i ‥ q + l)`, after the `outs` already there. -/
theorem ofListProofsAt_loop (hsA : SubstCAll p vis fe) {c v o l q : Word} (hc : H c) (hv : H v)
    {ps : List EIdx} {m0 : Mem} (hq : iwTop m0 = q.toNat) (hsl0 : L.Rom.SliceR m0 o l ps) :
    ∀ (rest : List EIdx) (n : Nat) (i : Word) (m mf : Mem) (a : AState) (outs : List EIdx),
      i.toNat + rest.length = l.toNat → ps.drop i.toNat = rest →
      StageR vis fe m a → IWGrow m0 m → q.toNat + l.toNat ≤ iwTop m →
      decHL m q.toNat i.toNat = some outs →
      ofListProofsAtW.loop1 p n m c v o l q i = some mf →
      ∃ ys a', (ofListProofsAt (decI c) (decE v) rest).run a = .ok (ys, a') ∧
        StageR vis fe mf a' ∧ IWGrow m0 mf ∧ q.toNat + l.toNat ≤ iwTop mf ∧
        decHL mf q.toNat l.toNat = some (outs ++ ys) := by
  intro rest
  induction rest with
  | nil =>
    intro n i m mf a outs hil _ hS hg hb hd hw
    cases n with
    | zero => simp [ofListProofsAtW.loop1] at hw
    | succ n =>
    have hil' : i = l := UInt64.toNat_inj.mp (by simpa using hil)
    subst hil'
    rw [ofListProofsAtW.loop1.arm2 _ _ _ _ _ _ _ _ _ (by simp), Option.some.injEq] at hw
    subst hw
    exact ⟨[], a, rfl, hS, hg, hb, by simpa using hd⟩
  | cons x rest ih =>
    intro n i m mf a outs hil hdr hS hg hb hd hw
    have hsl := L.Ind.SliceR.grow hsl0 hg
    cases n with
    | zero => simp [ofListProofsAtW.loop1] at hw
    | succ n =>
    have hlt : i < l := by rw [UInt64.lt_iff_toNat_lt]; simp at hil; omega
    rw [ofListProofsAtW.loop1.arm1 _ _ _ _ _ _ _ _ _ hlt] at hw
    obtain ⟨r1, m1, h1, hw⟩ := ntBW_some hw
    have hlen : ps.length = l.toNat := hsl.2.1.symm
    have hix : i.toNat < ps.length := by simp at hil; omega
    have hx : ps[i.toNat] = x := by
      have := congrArg List.head? hdr
      simp only [List.head?_drop, List.head?_cons, List.getElem?_eq_getElem hix] at this
      exact Option.some.inj this
    have hrd : erRd m (o + i) = x.word.toUInt64 := by
      have e := hsl.2.2 i.toNat hix
      rw [UInt64.ofNat_toNat, hx] at e
      rw [erRd_lo hS.iw (by rw [UInt64.toNat_add]; have := hsl.1; omega), e]
    rw [erRd_foldN, hrd] at h1
    obtain ⟨y, a1, hrun1, hS1, hg1, hl1, rfl⟩ :=
      hsA c v _ hc hv (L.Arena.idx_word_lt32 x) n m a r1 m1 hS h1
    rw [show decE x.word.toUInt64 = x from decI_word x] at hrun1
    have hqi : (q + i).toNat = q.toNat + i.toNat := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by have : iwTop m < 2 ^ 64 := UInt64.toNat_lt _; omega)
    obtain ⟨hSw, hGw, htw, -⟩ := wrIW_above (ws := [r1.headD 0]) (q := q + i) hS1 (hg.trans hg1)
      (by rw [hqi, ← hq]; omega) (by simp only [List.length_singleton]; have := hg1.iw; omega)
    have ew : wrIW m1 (q + i) [r1.headD 0] = m1.set64 IW (q + i) (r1.headD 0) := rfl
    rw [ew] at hSw hGw htw
    have hi1 : (i + 1).toNat = i.toNat + 1 := by
      have := UInt64.toNat_lt l
      rw [UInt64.toNat_add]; simp at hil ⊢; omega
    have hd1 : decHL (m1.set64 IW (q + i) (r1.headD 0)) q.toNat (i + 1).toNat =
        some (outs ++ [decI (r1.headD 0)]) := by
      rw [hi1]
      refine decHL_write m1 q i (r1.headD 0) outs hl1 hS1.iw.iwSize
        (by have := hS1.iw.iw; have := hg1.iw; omega) ?_
      rw [decHL_grow hg1 (by omega)]; exact hd
    obtain ⟨ys, a2, hrun2, hS2, hg2, hb2, hd2⟩ := ih n (i + 1) _ mf a1 _
      (by rw [hi1]; simp at hil; omega)
      (by rw [hi1, ← List.drop_drop, hdr]; rfl)
      hSw hGw (by rw [htw]; have := hg1.iw; omega) hd1 hw
    refine ⟨decI (r1.headD 0) :: ys, a2, ?_, hS2, hg2, hb2, by simpa using hd2⟩
    simp only [ofListProofsAt, StateT.run_bind, hrun1, L.Arena.except_ok_bind, hrun2]
    rfl

/-- **`of_list_proofs_at(c, v, o, l)` refines `ofListProofsAt`** for the proofs `ps` of the
`EREC` slice `(o, l)`: the substituted proofs, a fresh `IW` slice. -/
@[refines ConRon.Arena.ofListProofsAt]
theorem ofListProofsAt_ref (hX : OfListLoopProg p) (hsA : SubstCAll p vis fe) {c v : Word}
    (hc : H c) (hv : H v) (ps : List EIdx) (o l : Word) :
    CallRef p "of_list_proofs_at" [c, v, o, l]
      (fun m s => StageR vis fe m s ∧ L.Rom.SliceR m o l ps)
      (ofListProofsAt (decI c) (decE v) ps) (KeepPost vis fe (decRL (fun m => decHL m) 0)) := by
  refine CallRef.of_succ fun k m a r m' ⟨hS, hsl⟩ hcall => ?_
  have hw := callW_model (M := fun mm => ofListProofsAtW p (k + 1) mm c v o l)
    (ofListProofsAt_specW p hX.lOfListProofsAt (k + 1) · c v o l) hcall
  rw [ofListProofsAtW.arm1] at hw
  obtain ⟨r1, m1, h1, hw⟩ := ntBW_some hw
  obtain ⟨hq1, -, hk1, hroom, ht1⟩ := iwAlloc_fref p hX.lIwAlloc l k m r1 m1 hS.iw h1
  have hq : iwTop m = (r1.headD 0).toNat := by rw [hq1]; rfl
  cases hl : ofListProofsAtW.loop1 p (k + 1) m1 c v o l (r1.headD 0) 0 with
  | none => rw [hl] at hw; simp [ofListProofsAtW.k_loop1] at hw
  | some mf =>
  rw [hl, ofListProofsAtW.k_loop1.arm1, Option.some.injEq, Prod.mk.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  obtain ⟨ys, a', hrun, hS', hg', hb', hd'⟩ := ofListProofsAt_loop hsA hc hv hq hsl ps (k + 1) 0
    m1 mf a [] (by simpa using hsl.2.1.symm) rfl (hk1.2 _ _ _ hS) hk1.1 (by rw [ht1, hq]; exact Nat.le_refl _)
    (by simp [decHL, hslice?]) hl
  refine ⟨ys, a', hrun, hS', hg', ?_⟩
  unfold decRL
  simp only [L.getD_zero, show (0 + 1 : Nat) = 1 from rfl, L.getD_one, List.headD_cons,
    List.tail_cons]
  exact ⟨by simpa using hd', hb'⟩

end proofsAt

/-! ## The certificates' guards -/

/-- **A statement record's words**: `[hyps.off, hyps.len, concl]` at `q`. -/
theorem StmtAt.rd {m : Mem} {q : Word} {st : List EIdx × EIdx} (hI : IWOK m) (h : StmtAt m q st) :
    ∃ ho hl e : Word, rdW (m.arr64 IW) q = ho ∧ rdW (m.arr64 IW) (q + 1) = hl ∧
      rdW (m.arr64 IW) (q + 2) = e ∧ q.toNat + 3 ≤ iwTop m ∧ ho.toNat + hl.toNat ≤ iwTop m ∧
      decHL m ho.toNat hl.toNat = some st.1 ∧ H e ∧ st.2 = decE e := by
  obtain ⟨ho, hl, e0, ⟨hp3, h0, h1, h2⟩, hbd, hdh, he, hst2⟩ := h
  have hsz := hI.iwSize; have hiw := hI.iw
  refine ⟨ho, hl, e0, rdW_iw_of h0 rfl, rdW_iw_of h1 (L.toNat_add_one_of_lt (by omega)),
    rdW_iw_of h2 (word_add_two (by omega)), hp3, hbd, hdh, he, hst2⟩

section guards
variable {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv} {env : ConLeche.Env}
  {p : Prog}

/-- **`of_list_pin_guard_go` under `StageC`** (con-ron's `ofListPinGuardGo_run`): per statement
and proof the certificate's guard (`LitCertGuardC`), zipped. -/
theorem pgoC (hX : OfListLoopProg p) (hlg : LitCertGuardC p) (hkp : CrKeep p) :
    ∀ (ss : List (List EIdx × EIdx)) (xs : List (List ConLeche.Expr × ConLeche.Expr))
      (sps : List EIdx) (Ps : List ConLeche.Expr) (so sl po pl : Word) (k : Nat) (m m' : Mem)
      (a : AState) (r : List Word),
      callW p k "of_list_pin_guard_go" [vis, so, sl, po, pl] m = some (r, m') →
      StageC dn vis fe env m a → L.Stubs.CrOK m → StmtL m so.toNat sl.toNat ss →
      decHL m po.toNat pl.toNat = some sps → po.toNat + pl.toNat ≤ iwTop m →
      ConRon.Bridge.StmtsDenote a.store ss xs → Frontend.denoteEList a.store sps = some Ps →
      ∃ x a', (ofListPinGuardGo fe ss sps).run a = .ok (x, a') ∧ StageC dn vis fe env m' a' ∧
        CoreStep env fe a a' ∧ IWGrow m m' ∧ decW0B m' r x := by
  intro ss
  induction ss with
  | nil =>
    intro xs sps Ps so sl po pl k m m' a r hc hC _ hs _ _ _ _
    have hsl : sl = 0 := UInt64.toNat_inj.mp (by have := hs.2.1; simpa using this)
    cases k with
    | zero => rw [callW_zero] at hc; cases hc
    | succ k =>
    have hw := callW_model (M := fun mm => ofListPinGuardGoW p (k + 1) mm vis so sl po pl)
      (ofListPinGuardGo_specW p hX.lOfListPinGuardGo (k + 1) · vis so sl po pl) hc
    simp only [ofListPinGuardGoW, hsl, true_or, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    exact ⟨true, a, rfl, hC, CoreStep.refl hC.check, IWGrow.refl _, by simp [decW0B]⟩
  | cons st ss ih =>
    intro xs sps Ps so sl po pl k m m' a r hc hC hCr hs hd hb hsd hpr
    cases k with
    | zero => rw [callW_zero] at hc; cases hc
    | succ k =>
    have hw := callW_model (M := fun mm => ofListPinGuardGoW p (k + 1) mm vis so sl po pl)
      (ofListPinGuardGo_specW p hX.lOfListPinGuardGo (k + 1) · vis so sl po pl) hc
    have hS := hC.stage
    cases xs with
    | nil => exact hsd.elim
    | cons xq xrest =>
    obtain ⟨Hx, Ex⟩ := xq
    obtain ⟨hsd1, hsd2, hsd3⟩ := hsd
    obtain ⟨hsl0, q, hq0, hstm, hrest⟩ := StmtL.cons hS.iw hs
    cases sps with
    | nil =>
      have hpl : pl = 0 := UInt64.toNat_inj.mp (by have := decHL_length m hd; simp at this ⊢; omega)
      simp only [ofListPinGuardGoW, hpl, or_true, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      obtain ⟨tys, concl⟩ := st
      exact ⟨true, a, rfl, hC, CoreStep.refl hC.check, IWGrow.refl _, by simp [decW0B]⟩
    | cons sp sprest =>
    obtain ⟨P, Ps', hP, hPs, rfl⟩ := ConRon.Bridge.denoteEList_cons hpr
    obtain ⟨hpl0, hpwlt, rfl, hdrest⟩ := decHL_cons_iw hS.iw.iwSize hd
    obtain ⟨ho, hl, e0, rq1, rq2, rq3, hq3, hbd, hdh, he, hst2⟩ := StmtAt.rd hS.iw hstm
    obtain ⟨tys, concl⟩ := st
    simp only at hdh hst2
    subst hst2
    simp only [ofListPinGuardGoW, hsl0, hpl0, or_self, ↓reduceIte, hq0, rq1, rq2, rq3] at hw
    obtain ⟨r1, m1, h1, hw⟩ := ntBW_some hw
    obtain ⟨x1, a1, hrun1, hC1, c1, hg1, hd1⟩ :=
      hlg h1 hC hdh hbd he hpwlt hsd1 hsd2 hP hCr
    have hCr1 := hkp.call (im_mem _ rfl) h1 hCr
    have hrun1' : (litCertGuard fe tys (decE e0) (decI (rdW (m.arr64 IW) po))).run a =
        .ok (x1, a1) := hrun1
    simp only [ofListPinGuardGo, StateT.run_bind, hrun1', L.Arena.except_ok_bind]
    by_cases z1 : r1.headD 0 = 0
    · simp only [z1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hw
      obtain ⟨rfl, rfl⟩ := hw
      have hx1 := decW0B_false hd1 z1
      subst hx1
      exact ⟨false, a1, rfl, hC1, c1, hg1, by simp [decW0B]⟩
    have hx1 := decW0B_true hd1 z1
    subst hx1
    simp only [z1, ↓reduceIte] at hw
    obtain ⟨r2, m2, h2, hw⟩ := ntBW_some hw
    simp only [Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hplp : 0 < pl.toNat :=
      Nat.pos_of_ne_zero fun e => hpl0 (UInt64.toNat_inj.mp (by simpa using e))
    have hpo1 : (po + 1).toNat = po.toNat + 1 := by
      have : iwTop m < 2 ^ 64 := UInt64.toNat_lt _
      rw [UInt64.toNat_add]; simp; omega
    have hpl1 : (pl - 1).toNat = pl.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp
    obtain ⟨x2, a2, hrun2, hC2, c2, hg2, hd2⟩ := ih xrest sprest Ps' (so + 1) (sl - 1) (po + 1)
      (pl - 1) k m1 m2 a1 r2 h2 hC1 hCr1 (hrest.grow hg1)
      (by rw [decHL_grow hg1 (by rw [hpo1, hpl1]; omega)]; exact hdrest)
      (by rw [hpo1, hpl1]; have := hg1.iw; omega) (ConRon.Bridge.StmtsDenote.mono c1.ext _ _ hsd3)
      (ConRon.Bridge.denoteEList_ext c1.ext _ _ hPs)
    exact ⟨x2, a2, hrun2, hC2, c1.trans c2, hg1.trans hg2, by simpa [decW0B] using hd2⟩

/-- **`of_list_pin_guard` under `StageC`** (con-ron's `ofListPinGuard_run`): the certificates'
guards (`pgoC`), the type pins' (`tpsgC`), for `String.ofList` its pin's (`ggC`). -/
theorem olpgC (hX : OfListLoopProg p) (hlg : LitCertGuardC p) (hcl : LeafClosed p) (hkp : CrKeep p)
    (hcrf : L.Ind.CrfF p) {ss : List (List EIdx × EIdx)}
    {xs : List (List ConLeche.Expr × ConLeche.Expr)} {sps : List EIdx} {Ps : List ConLeche.Expr}
    {iso so sl ps po pl : Word} {ip : INatOpPinSet} {psP : ConLeche.NatOpPinSet}
    {nm : ConLeche.Name} {k : Nat} {m m' : Mem} {a : AState} {r : List Word}
    (hcall : callW p k "of_list_pin_guard" [vis, iso, so, sl, ps, po, pl] m = some (r, m'))
    (hC : StageC dn vis fe env m a) (hCr : L.Stubs.CrOK m) (hs : StmtL m so.toNat sl.toNat ss)
    (hd : decHL m po.toNat pl.toNat = some sps) (hb : po.toNat + pl.toNat ≤ iwTop m)
    (hsd : ConRon.Bridge.StmtsDenote a.store ss xs) (hpr : Frontend.denoteEList a.store sps = some Ps)
    (hP : PinSetR m ps ip) (hps : PinSetDenote a.store ip psP)
    (hiso : (iso != 0) = true ↔ nm = ConLeche.stringOfListName) :
    ∃ x a', (ofListPinGuard fe (iso != 0) ss ip sps).run a = .ok (x, a') ∧
      StageC dn vis fe env m' a' ∧ CoreStep env fe a a' ∧ IWGrow m m' ∧ decW0B m' r x := by
  cases k with
  | zero => rw [callW_zero] at hcall; cases hcall
  | succ k =>
  have hw := callW_model (M := fun mm => ofListPinGuardW p (k + 1) mm vis iso so sl ps po pl)
    (ofListPinGuard_specW p hX.lOfListPinGuard (k + 1) · vis iso so sl ps po pl) hcall
  simp only [ofListPinGuardW] at hw
  have hD6 := hX.toDmProg8.toDmProg7.toDmProg6
  -- the certificates' guards
  obtain ⟨r1, m1, h1, hw⟩ := ntBW_some hw
  obtain ⟨x1, a1, hrun1, hC1, c1, hg1, hd1⟩ :=
    pgoC hX hlg hkp ss xs sps Ps so sl po pl k m m1 a r1 h1 hC hCr hs hd hb hsd hpr
  have hCr1 := hkp.call (im_mem _ rfl) h1 hCr
  simp only [ofListPinGuard, StateT.run_bind, hrun1, L.Arena.except_ok_bind]
  by_cases z1 : r1.headD 0 = 0
  · simp only [z1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    rw [decW0B_false hd1 z1]
    exact ⟨false, a1, rfl, hC1, c1, hg1, by simp [decW0B]⟩
  rw [decW0B_true hd1 z1]
  simp only [z1, ↓reduceIte] at hw
  -- the type pins' guards
  obtain ⟨r2, m2, h2, hw2⟩ := ntBW_some hw
  have hP1 := PinSetR.grow hP hg1
  obtain ⟨e2, hd2⟩ := ofListTypePinsOf_call hX hP1 hC1.stage.iw h2
  rw [e2] at hw2
  obtain ⟨r3, m3, h3, hw⟩ := ntBW_some hw2
  have hps1 := (ConRon.Bridge.PinsDenote.mono c1.ext [ip] [psP] ⟨hps, trivial⟩).1
  obtain ⟨x3, a3, hrun3, hC3, c3, hg3, hd3⟩ := tpsgC hD6 hcl hkp hcrf _ _ _ _ k m1 a1 r3 m3 hC1
    hCr1 hd2 (ConRon.Bridge.ofListTypePinsOf_denote hps1 hiso) h3
  have hCr3 := hkp.call (im_mem _ rfl) h3 hCr1
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, hrun3,
    L.Arena.except_ok_bind]
  by_cases z3 : r3.headD 0 = 0
  · simp only [z3, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    rw [decW0B_false hd3 z3]
    exact ⟨false, a3, rfl, hC3, c1.trans c3, hg1.trans hg3, by simp [decW0B]⟩
  rw [decW0B_true hd3 z3]
  simp only [z3, ↓reduceIte] at hw
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hi : iso = 0
  · have hb0 : (iso != 0) = false := by simp [hi]
    simp only [hi, ne_eq, not_true_eq_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    rw [hb0]
    exact ⟨true, a3, rfl, hC3, c1.trans c3, hg1.trans hg3, by simp [decW0B]⟩
  -- `String.ofList`'s pin
  have hb1 : (iso != 0) = true := by simpa using hi
  simp only [hi, ne_eq, not_false_eq_true, ↓reduceIte, erRd_foldN] at hw
  obtain ⟨r4, m4, h4, hw⟩ := ntBW_some hw
  simp only [Option.some.injEq, Prod.mk.injEq] at hw
  obtain ⟨rfl, rfl⟩ := hw
  have hP3 := PinSetR.grow hP1 hg3
  rw [PinSetR.rdL hP3 hC3.stage.iw (x := 41) (by decide), PinSetR.ofListPin hP3] at h4
  have hps3 := (ConRon.Bridge.PinsDenote.mono (c1.trans c3).ext [ip] [psP] ⟨hps, trivial⟩).1
  obtain ⟨x4, a4, hrun4, hC4, c4, hg4, hd4, -⟩ := ggC hD6 hcrf h4 hC3 (L.Arena.idx_word_lt32 _)
    (by rw [decI_word]; exact hps3.ofListPin) hCr3
  rw [decI_word] at hrun4
  rw [hb1]
  exact ⟨x4, a4, by simpa using hrun4, hC4, (c1.trans c3).trans c4, (hg1.trans hg3).trans hg4,
    by simpa [decW0B] using hd4⟩

end guards

/-! ## `check_tele_certs` -/

theorem denoteEList_len {st : ConRon.Arena.EStore} :
    ∀ {l : List EIdx} {L : List ConLeche.Expr}, Frontend.denoteEList st l = some L → L.length = l.length
  | [], L, h => by simp only [Frontend.denoteEList, Option.some.injEq] at h; subst h; rfl
  | x :: xs, L, h => by
    obtain ⟨y, ys, -, hys, rfl⟩ := ConRon.Bridge.denoteEList_cons h
    simp [denoteEList_len hys]

section tele
variable {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv} {env : ConLeche.Env}
  {p : Prog}

/-- **`check_tele_certs` refines `checkTeleCerts` under `StageC`, both outcomes** (con-ron's
`checkTeleCerts_bridge`), by induction on the statements: the guard (`LitCertGuardC`), the proof
applied to its binders (`teleApplied_ref`), its type and the comparison by the knot's `StageT`
sims at the binders' depth; the statements scoped (`teleScopedB`), the proofs closed by their
guard. -/
theorem tc_ref (hX : OfListLoopProg p) (hlg : LitCertGuardC p) (hq : KnotStageProg p)
    (hcl : LeafClosed p) (hkp : CrKeep p) (henv : ConLeche.EnvWF env) :
    ∀ (ss : List (List EIdx × EIdx)) (xs : List (List ConLeche.Expr × ConLeche.Expr))
      (proofs : List EIdx) (ps : List ConLeche.Expr) (so sl po pl : Word) (k : Nat), k ≤ 2 ^ 62 →
      ∀ (m : Mem) (a : AState), StageC dn vis fe env m a → L.Stubs.CrOK m →
      StmtL m so.toNat sl.toNat ss → decHL m po.toNat pl.toNat = some proofs →
      po.toNat + pl.toNat ≤ iwTop m → ConRon.Bridge.StmtsDenote a.store ss xs →
      Frontend.denoteEList a.store proofs = some ps →
      (∀ q ∈ xs, ConLeche.teleScopedB 0 q.1 = true ∧ q.2.wscopedB q.1.length = true) →
      RefE (CoreStubsE p) (checkTeleCertsE p k m vis so sl po pl)
        (checkTeleCerts V fe ss proofs) a
        (fun v x a' => DmPost dn vis fe env m a v.1 v.2 x a') := by
  intro ss
  induction ss with
  | nil =>
    intro xs proofs ps so sl po pl k hk m a hC hCr hs hd hb hsd hpr hwq
    have hsl : sl = 0 := UInt64.toNat_inj.mp (by have := hs.2.1; simpa using this)
    cases k with
    | zero => rw [checkTeleCertsE.eq_1]; exact RefE.of_cls0 (by simp)
    | succ k =>
    cases proofs with
    | nil =>
      have hpl : pl = 0 := UInt64.toNat_inj.mp (by have := decHL_length m hd; simp at this ⊢; omega)
      rw [checkTeleCertsE.arm1 p k m vis so sl po pl ⟨hsl, hpl⟩]
      exact RefE.ret rfl ⟨hC, CoreStep.refl hC.check, IWGrow.refl _, by simp [decW0B], hCr⟩
    | cons pf pfs =>
      have hpl : pl ≠ 0 := fun e => by
        have := decHL_length m hd; rw [e] at this; simp at this
      rw [checkTeleCertsE.arm2 p k m vis so sl po pl (fun h => hpl h.2) (Or.inl hsl)]
      exact RefE.ret rfl ⟨hC, CoreStep.refl hC.check, IWGrow.refl _, by simp [decW0B], hCr⟩
  | cons st ss ih =>
    rcases st with ⟨tys, concl⟩
    intro xs proofs ps so sl po pl k hk m a hC hCr hs hd hb hsd hpr hwq
    have hS := hC.stage
    cases xs with
    | nil => exact hsd.elim
    | cons xq xrest =>
    obtain ⟨Tys, C⟩ := xq
    obtain ⟨hsd1, hsd2, hsd3⟩ := hsd
    obtain ⟨hwt, hwc⟩ := hwq (Tys, C) (by simp)
    obtain ⟨hsl0, q, hq0, hstm, hrest⟩ := StmtL.cons hS.iw hs
    cases k with
    | zero => rw [checkTeleCertsE.eq_1]; exact RefE.of_cls0 (by simp)
    | succ k =>
    have hk' : k ≤ 2 ^ 62 := by omega
    cases proofs with
    | nil =>
      have hpl : pl = 0 := UInt64.toNat_inj.mp (by have := decHL_length m hd; simp at this ⊢; omega)
      rw [checkTeleCertsE.arm2 p k m vis so sl po pl (fun h => hsl0 h.1) (Or.inr hpl)]
      exact RefE.ret rfl ⟨hC, CoreStep.refl hC.check, IWGrow.refl _, by simp [decW0B], hCr⟩
    | cons pf pfs =>
    obtain ⟨px, pxs, hpx, hpxs, rfl⟩ := ConRon.Bridge.denoteEList_cons hpr
    obtain ⟨hpl0, hpwlt, hpf, hdrest⟩ := decHL_cons_iw hS.iw.iwSize hd
    subst hpf
    obtain ⟨ho, hl, e0, rq1, rq2, rq3, hq3, hbd, hdh, he, hst2⟩ := StmtAt.rd hS.iw hstm
    simp only at hdh hst2
    subst hst2
    rw [checkTeleCertsE.arm3 p k m vis so sl po pl (fun h => hsl0 h.1)
      (by rintro (h | h); exact hsl0 h; exact hpl0 h)]
    have hsz := hS.iw.iwSize
    have hlt : iwTop m < 2 ^ 64 := UInt64.toNat_lt _
    have hlenT : hl.toNat = tys.length := (decHL_length m hdh).symm
    have hlen : hl.toNat = Tys.length := by rw [hlenT]; exact (denoteEList_len hsd1).symm
    have hplp : 0 < pl.toNat :=
      Nat.pos_of_ne_zero (fun e' => hpl0 (UInt64.toNat_inj.mp (by simpa using e')))
    have hpo1 : (po + 1).toNat = po.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    have hpl1 : (pl - 1).toNat = pl.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp
    have hpo : po.toNat < iwTop m := by omega
    have hq0' : q.toNat < iwTop m := by omega
    have hq1 : (q + 1).toNat < iwTop m := by rw [L.toNat_add_one_of_lt (by omega)]; omega
    have hq2 : (q + 2).toNat < iwTop m := by rw [word_add_two (by omega)]; omega
    rw [hq0, rq1, rq2, rq3]
    simp only [checkTeleCerts]
    -- the guard
    refine RefE.bindLift (fun _ => checkTeleCertsE.k_lit_cert_guard.none ..) fun r1 m1 h1' => ?_
    obtain ⟨x1, a1, hrun1, hC1, c1, hg1, hd1⟩ :=
      hlg h1' hC hdh hbd he hpwlt hsd1 hsd2 hpx hCr
    have hCr1 := hkp.call (im_mem _ rfl) h1' hCr
    obtain ⟨-, hgv⟩ := ConRon.Bridge.litCertGuard_run hC.check hsd1 hsd2 hpx hrun1
    have hrun1' : (litCertGuard fe tys (decE e0) (decI (rdW (m.arr64 IW) po))).run a =
        .ok (x1, a1) := hrun1
    refine ⟨_, _, hrun1', ?_⟩
    rw [checkTeleCertsE.k_lit_cert_guard.eq_2]
    refine RefE.retIf (decW0B_false hd1) (fun hb => by rw [← hd1.1] at hb; simpa using hb)
      (fun _ => ⟨hC1, c1, hg1, by simp [decW0B], hCr1⟩) fun z1 hx1 => ?_
    have hg' : ConLeche.teleCertGuard env Tys C px = true := by rw [← hgv, hx1]
    have hg'' := hg'
    simp only [ConLeche.teleCertGuard, Bool.and_eq_true, Bool.not_eq_true'] at hg''
    have hPf : px.hasFvar = false := hg''.1.1.1.1.2
    -- the proof applied to its binders
    rw [rdW_iw_grow hg1 hpo, rdW_iw_grow hg1 hq0', rq1, rdW_iw_grow hg1 hq1, rq2]
    refine RefE.bindLift (fun _ => checkTeleCertsE.k_tele_applied.none ..) fun r2 m2 h2' => ?_
    rw [checkTeleCertsE.k_tele_applied.arm1]
    obtain ⟨x2, a2, hrun2, hS2, hg2, hl2, rfl⟩ :=
      teleApplied_ref (vis := vis) (fe := fe) hX tys (rdW (m.arr64 IW) po) 0 ho hl k m1 a1 r2 m2
        ⟨hC1.stage, hpwlt, by rw [decHL_grow hg1 hbd]; exact hdh, Nat.le_trans hbd hg1.iw,
          by simp; omega⟩ h2'
    have hCr2 := hkp.call (im_mem _ rfl) h2' hCr1
    obtain ⟨hi2, hap⟩ := ConRon.Bridge.teleApplied_run tys Tys _ px 0 hC1.check.state
      (ConRon.Bridge.denote_ext hpx c1.ext) (ConRon.Bridge.denoteEList_ext c1.ext _ _ hsd1) hrun2
    have c2 := ConRon.Bridge.CoreStep.of_istep hC1.check hi2
    have hC2 := StageC.of_core hC1 hS2 (callW_leafFrame hcl (leaf_mem _ (by decide)) h2') c2
    have c02 := c1.trans c2
    have hG2 : IWGrow m m2 := hg1.trans hg2
    have hwsA : ConLeche.Expr.WScoped Tys.length (ConLeche.teleApplied px 0 Tys) :=
      ConLeche.Expr.WScoped.of_wscopedB (ConLeche.teleApplied_wscopedB Tys px 0
        (ConLeche.wscopedB_of_not_hasFvar hPf) hwt (by omega))
    have hwsC : ConLeche.Expr.WScoped Tys.length C := ConLeche.Expr.WScoped.of_wscopedB hwc
    refine ⟨_, _, hrun2, ?_⟩
    -- the type
    rw [rdW_iw_grow hG2 hq1, rq2, ← hlenT]
    refine RefE.bindCall (fun _ => checkTeleCertsE.k_infer_type_core.eq_1 ..)
      (fun hcE _ h5 => hcE.inferTypeCore k hk' hC2.stageT hl (r2.headD 0) hl2 _ h5)
      (fun b h5 => hq.inferTypeCore_sim k hk' hC2.stageT hl (r2.headD 0) hl2 b.1 b.2 h5)
      fun r5 m5 x5 a5 h5 hrun5 ⟨hT5, hg5, hl5, hx5⟩ => ?_
    rw [checkTeleCertsE.k_infer_type_core.arm1]
    subst hx5
    rw [hlen] at hrun5
    obtain ⟨hck5, hx5', hp5, tpx, htp5, hwstp, -⟩ := infer_check henv hC2.check hap hwsA hrun5
    have c5 : CoreStep env fe a2 a5 := ⟨hck5, hx5', hp5⟩
    have hC5 := L.Ind.StageC.of_T hT5 hck5
    have c05 := c02.trans c5
    have hG5 : IWGrow m m5 := hG2.trans hg5
    have hCr5 := hkp.call (im_mem _ rfl) (callW_of_callE h5) hCr2
    -- the comparison
    rw [rdW_iw_grow hG5 hq1, rq2, rdW_iw_grow hG5 hq2, rq3]
    refine RefE.bindCall (fun _ => checkTeleCertsE.k_is_def_eq_core.eq_1 ..)
      (fun hcE _ h7 => hcE.isDefEqCore k hk' hC5.stageT hl (r5.headD 0) e0 hl5 he _ h7)
      (fun b h7 => hq.isDefEqCore_sim k hk' hC5.stageT hl (r5.headD 0) e0 hl5 he b.1 b.2 h7)
      fun r7 m7 x7 a7 h7 hrun7 ⟨hT7, hg7, hd7⟩ => ?_
    have hCr7 := hkp.call (im_mem _ rfl) (callW_of_callE h7) hCr5
    rw [hlen] at hrun7
    obtain ⟨hck7, hx7', hp7, -⟩ := defeq_check henv hC5.check htp5
      (ConRon.Bridge.denote_ext hsd2 c05.ext) hwstp hwsC hrun7
    have c7 : CoreStep env fe a5 a7 := ⟨hck7, hx7', hp7⟩
    have hC7 := L.Ind.StageC.of_T hT7 hck7
    have c07 := c05.trans c7
    have hG7 : IWGrow m m7 := hG5.trans hg7
    rw [checkTeleCertsE.k_is_def_eq_core.eq_2]
    refine RefE.retIf (fun z7 => hd7 ▸ L.Arena.decBool_false_of z7)
      (fun hb => by simpa [← hd7, decBool] using hb)
      (fun _ => ⟨hC7, c07, hG7, by simp [decW0B], hCr7⟩) fun z7 _ => ?_
    have hdr1 : decHL m7 (po + 1).toNat (pl - 1).toNat = some pfs := by
      rw [decHL_grow hG7 (by rw [hpo1, hpl1]; omega)]; exact hdrest
    refine (ih xrest pfs pxs (so + 1) (sl - 1) (po + 1) (pl - 1) k (by omega) m7 a7 hC7 hCr7
      (hrest.grow hG7) hdr1 (by rw [hpo1, hpl1]; have := hG7.iw; omega)
      (ConRon.Bridge.StmtsDenote.mono c07.ext _ _ hsd3)
      (ConRon.Bridge.denoteEList_ext c07.ext _ _ hpxs)
      (fun q hq => hwq q (List.mem_cons_of_mem _ hq))).mono ?_
    exact fun _ _ _ hR => ⟨hR.stage, c07.trans hR.core, hG7.trans hR.grow, hR.res, hR.cr⟩

/-- **`check_of_list_certs_at` refines `checkOfListCertsAt` under `StageC`, both outcomes**
(con-ron's `checkOfListCertsAt_bridge`): the type pins (`ctp_ref`), for `String.ofList` the stored
`List.utf8Encode` against the pin (`utf8EncodeStored_ref`, `is_def_eq_core` at depth 0), the
certificates (`tc_ref`); every closedness fact from the variant's guard (`ofListPinGuard_closed`). -/
theorem coa_ref (hX : OfListLoopProg p) (hlg : LitCertGuardC p) (hq : KnotStageProg p)
    (hcl : LeafClosed p) (hkp : CrKeep p) (henv : ConLeche.EnvWF env) {iso so sl ps po pl : Word}
    {ip : INatOpPinSet} {psP : ConLeche.NatOpPinSet} {nm : ConLeche.Name} {vE : ConLeche.Expr}
    {ss : List (List EIdx × EIdx)} {sps : List EIdx} (hvf : vE.hasFvar = false) {k : Nat}
    (hk : k ≤ 2 ^ 62) {m : Mem} {a : AState} (hC : StageC dn vis fe env m a)
    (hCr : L.Stubs.CrOK m) (hs : StmtL m so.toNat sl.toNat ss)
    (hd : decHL m po.toNat pl.toNat = some sps) (hb : po.toNat + pl.toNat ≤ iwTop m)
    (hP : PinSetR m ps ip) (hps : PinSetDenote a.store ip psP)
    (hiso : (iso != 0) = true ↔ nm = ConLeche.stringOfListName)
    (hsd : ConRon.Bridge.StmtsDenote a.store ss (ConLeche.ofListCertStmtsAt nm vE))
    (hsp : Frontend.denoteEList a.store sps = some (ConLeche.ofListProofsAt psP nm vE))
    (hpg : ConLeche.ofListPinGuard env nm vE psP = true) :
    RefE (CoreStubsE p) (checkOfListCertsAtE p k m vis iso so sl ps po pl)
      (checkOfListCertsAt V fe (iso != 0) ss ip sps) a
      (fun v x a' => DmPost dn vis fe env m a v.1 v.2 x a') := by
  cases k with
  | zero => rw [checkOfListCertsAtE.eq_1]; exact RefE.of_cls0 (by simp)
  | succ k =>
  have hk' : k ≤ 2 ^ 62 := by omega
  rw [checkOfListCertsAtE.arm1]
  obtain ⟨hcl', hpcl⟩ := ConRon.Bridge.ofListPinGuard_closed hpg
  have hws := ConLeche.ofListCertStmtsAt_wscopedB (c := nm) hvf
  -- the certificates, from a state past the type pins (and the pin)
  have certs : ∀ (m2 : Mem) (a2 : AState), StageC dn vis fe env m2 a2 → L.Stubs.CrOK m2 →
      IWGrow m m2 → CoreStep env fe a a2 →
      RefE (CoreStubsE p) (checkTeleCertsE p k m2 vis so sl po pl) (checkTeleCerts V fe ss sps) a2
        (fun v x a' => DmPost dn vis fe env m a v.1 v.2 x a') := by
    intro m2 a2 hC2 hCr2 hg2 c2
    refine (tc_ref hX hlg hq hcl hkp henv ss _ sps _ so sl po pl k hk' m2 a2 hC2 hCr2
      (hs.grow hg2) (by rw [decHL_grow hg2 hb]; exact hd) (Nat.le_trans hb hg2.iw)
      (ConRon.Bridge.StmtsDenote.mono c2.ext _ _ hsd) (ConRon.Bridge.denoteEList_ext c2.ext _ _ hsp)
      hws).mono ?_
    exact fun _ _ _ hR => ⟨hR.stage, c2.trans hR.core, hg2.trans hR.grow, hR.res, hR.cr⟩
  simp only [checkOfListCertsAt]
  -- the type pins
  refine RefE.onlySim (fun _ => checkOfListCertsAtE.k_of_list_type_pins_of.none ..)
    (fun _ _ h => h) fun r1 m1 h1 => ?_
  obtain ⟨e1, hd1⟩ := ofListTypePinsOf_call hX hP hC.stage.iw h1
  rw [checkOfListCertsAtE.k_of_list_type_pins_of.arm1, e1]
  rw [e1] at h1
  have hCr1 := hkp.call (im_mem _ rfl) h1 hCr
  refine RefE.bindE (fun _ => checkOfListCertsAtE.k_check_type_pins.none ..) id
    (ctp_ref hX.toDmProg8 hq hcl hkp henv _ _ _ _ k hk' m a hC hCr1 hd1
      (ConRon.Bridge.ofListTypePinsOf_denote hps hiso) hcl')
    fun ⟨r2, m2⟩ x2 a2 _ hR2 => ?_
  rw [checkOfListCertsAtE.k_check_type_pins.eq_2]
  by_cases z2 : r2 = 0
  · rw [ite_eq_left z2, decW0B_false hR2.res (by simpa using z2)]
    exact RefE.ret rfl ⟨hR2.stage, hR2.core, hR2.grow, by simp [decW0B], hR2.cr⟩
  rw [ite_eq_right z2, decW0B_true hR2.res (by simpa using z2)]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hi : iso = 0
  · have hb0 : (iso != 0) = false := by simp [hi]
    rw [ite_eq_right (by simpa using hi), hb0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [checkOfListCertsAtE.j1.arm1]
    exact certs m2 a2 hR2.stage hR2.cr hR2.grow hR2.core
  have hb1 : (iso != 0) = true := by simpa using hi
  have hnm : nm = ConLeche.stringOfListName := hiso.mp hb1
  rw [ite_eq_left hi, hb1]
  simp only [↓reduceIte]
  -- the stored `List.utf8Encode`
  refine RefE.bindLift (fun _ => checkOfListCertsAtE.k_utf8_encode_stored.none ..)
    fun r3 m3 h3 => ?_
  rw [checkOfListCertsAtE.k_utf8_encode_stored.arm1]
  obtain ⟨x3, a3, hrun3, hS3, hg3, hl3, rfl⟩ :=
    utf8EncodeStored_ref (vis := vis) (fe := fe) hX.toStrCertProg k m2 a2 r3 m3 hR2.stage.stage h3
  have hCr3 := hkp.call (im_mem _ rfl) h3 hR2.cr
  obtain ⟨hck3, hx3, hp3, hue3⟩ := ConRon.Bridge.AM.of_run (P := fun t => t = a2) rfl hrun3
    (ConRon.Bridge.Core.utf8EncodeStored_spec a2 hR2.stage.check)
  have c3 : CoreStep env fe a2 a3 := ⟨hck3, hx3, hp3⟩
  have hC3 := StageC.of_core hR2.stage hS3 (callW_leafFrame hcl (leaf_mem _ (by decide)) h3) c3
  have hG3 : IWGrow m m3 := hR2.grow.trans hg3
  have c03 := hR2.core.trans c3
  refine ⟨_, _, hrun3, ?_⟩
  -- against the pin
  have hP3 := PinSetR.grow hP hG3
  simp only [erRd_foldN]
  rw [PinSetR.rdL hP3 hC3.stage.iw (x := 41) (by decide), PinSetR.ofListPin hP3]
  have hps3 := (ConRon.Bridge.PinsDenote.mono c03.ext [ip] [psP] ⟨hps, trivial⟩).1
  refine RefE.bindCall (fun _ => checkOfListCertsAtE.k_is_def_eq_core.eq_1 ..)
    (Q := fun b a₁ x => StageT dn vis fe b.2 a₁ ∧ IWGrow m3 b.2 ∧ decBool b.1 = x)
    (fun hcE _ h4 => by
      have := hcE.isDefEqCore k hk' hC3.stageT 0 (r3.headD 0) _ hl3 (L.Arena.idx_word_lt32 _) _ h4
      rwa [decI_word] at this)
    (fun b h4 => by
      have := hq.isDefEqCore_sim k hk' hC3.stageT 0 (r3.headD 0) _ hl3
        (L.Arena.idx_word_lt32 _) b.1 b.2 h4
      rwa [decI_word] at this)
    fun r4 m4 x4 a4 h4 hrun4 ⟨hT4, hg4, hd4⟩ => ?_
  have hCr4 := hkp.call (im_mem _ rfl) (callW_of_callE h4) hCr3
  obtain ⟨hck4, hx4', hp4, -⟩ := defeq_check henv hC3.check hue3 hps3.ofListPin (ConRon.Bridge.utf8EncodeStored_wscoped henv)
    (ConLeche.Expr.WScoped.of_not_hasFvar (hpcl hnm)) hrun4
  have c4 : CoreStep env fe a3 a4 := ⟨hck4, hx4', hp4⟩
  have hC4 := L.Ind.StageC.of_T hT4 hck4
  have hG4 : IWGrow m m4 := hG3.trans hg4
  rw [checkOfListCertsAtE.k_is_def_eq_core.eq_2]
  by_cases z4 : r4.headD 0 = 0
  · rw [ite_eq_left z4, ← hd4]
    simp only [decBool, z4, bne_self_eq_false, Bool.not_false, ↓reduceIte]
    exact RefE.ret rfl ⟨hC4, c03.trans c4, hG4, by simp [decW0B], hCr4⟩
  rw [ite_eq_right z4, ← hd4]
  simp only [decBool, bne_iff_ne.mpr z4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [checkOfListCertsAtE.j1.arm1]
  exact certs m4 a4 hC4 hCr4 hG4 (c03.trans c4)

end tele

section loop
variable {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv} {env : ConLeche.Env}
  {p : Prog}

/-- **The variant loop's model refines `checkOfListLoop` under `StageC`, both outcomes**
(con-ron's `checkOfListLoop_bridge`), by induction on the variants: per variant its proofs
substituted (`ofListProofsAt_ref`), the guard (`olpgC`), on `true` the attempt (`coa_ref`); a
declined variant moves on; no variant left is the twin's `fail`. -/
theorem loopE_ref (hX : OfListLoopProg p) (hlg : LitCertGuardC p) (hq : KnotStageProg p)
    (hcl : LeafClosed p) (hkp : CrKeep p) (hcrf : L.Ind.CrfF p) (hsA : SubstCAll p vis fe)
    (henv : ConLeche.EnvWF env) (c v iso so sl : Word) (hc : H c) (hv : H v) {nm : ConLeche.Name}
    {vE : ConLeche.Expr} (hvf : vE.hasFvar = false) (ss : List (List EIdx × EIdx))
    (hiso : (iso != 0) = true ↔ nm = ConLeche.stringOfListName) :
    ∀ (ips : List INatOpPinSet) (psPs : List ConLeche.NatOpPinSet) (vo vl : Word) (k : Nat),
      k ≤ 2 ^ 62 → ∀ (m : Mem) (a : AState),
      StageC dn vis fe env m a → L.Stubs.CrOK m → PinsIW m vo.toNat vl.toNat ips →
      PinsDenote a.store ips psPs → denoteN a.store.ns (decI c) = some nm →
      denoteE a.store (decE v) = some vE → StmtL m so.toNat sl.toNat ss →
      ConRon.Bridge.StmtsDenote a.store ss (ConLeche.ofListCertStmtsAt nm vE) →
      RefE (CoreStubsE p) (checkOfListLoopE p k m vis c v iso so sl vo vl)
        (checkOfListLoop V fe (decI c) (decE v) (iso != 0) ss ips) a
        (fun w _ a' => PinPost dn vis fe env m a w.2 a') := by
  intro ips
  induction ips with
  | nil =>
    intro psPs vo vl k hk m a hC _ hI _ _ _ _ _
    have hvl : vl = 0 := UInt64.toNat_inj.mp (by have := hI.2.1; simpa using this)
    cases k with
    | zero => rw [checkOfListLoopE.eq_1]; exact RefE.of_cls0 (by simp)
    | succ k =>
    simp only [checkOfListLoop]
    by_cases hi : iso = 0
    · rw [checkOfListLoopE.abort2 p k m vis c v iso so sl vo vl hvl hi,
        ite_eq_right (by simp [hi])]
      exact fun _ => ErrClaim.fail _ (.notImplemented _) rfl
    · rw [checkOfListLoopE.abort1 p k m vis c v iso so sl vo vl hvl hi,
        ite_eq_left (by simpa using hi)]
      exact fun _ => ErrClaim.fail _ (.notImplemented _) rfl
  | cons ip rest ih =>
    intro psPs vo vl k hk m a hC hCr hI hpd hn hvd hs hsd
    cases psPs with
    | nil => exact hpd.elim
    | cons psP restP =>
    obtain ⟨hq0, hrestP⟩ := hpd
    cases k with
    | zero => rw [checkOfListLoopE.eq_1]; exact RefE.of_cls0 (by simp)
    | succ k =>
    have hk' : k ≤ 2 ^ 62 := by omega
    have hS := hC.stage
    obtain ⟨hb, hl, hj⟩ := hI
    have hvl0 : vl ≠ 0 := fun e => by rw [e] at hl; simp at hl
    rw [checkOfListLoopE.arm1 p k m vis c v iso so sl vo vl hvl0]
    obtain ⟨ps, hps, hP⟩ := hj 0 (by simp)
    replace hP : PinSetR m ps ip := by simpa using hP
    have hpsw : rdW (m.arr64 IW) vo = ps := rdW_iw_of (by simpa using hps) rfl
    have hlpos : 0 < vl.toNat :=
      Nat.pos_of_ne_zero (fun e' => hvl0 (UInt64.toNat_inj.mp (by simpa using e')))
    have hvo1 : (vo + 1).toNat = vo.toNat + 1 := by
      have := hS.iw.iw; have := hS.iw.iwSize
      rw [UInt64.toNat_add]; simp; omega
    have hvl1 : (vl - 1).toNat = vl.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simp; omega)]; simp
    have hrestI : ∀ m2, IWGrow m m2 → PinsIW m2 (vo + 1).toNat (vl - 1).toNat rest := by
      intro m2 hg
      have h0 : PinsIW m (vo + 1).toNat (vl - 1).toNat rest := by
        rw [hvo1, hvl1]
        refine ⟨by simp at hl; omega, by simp at hl; omega, fun j hj' => ?_⟩
        obtain ⟨ps2, hp2, hP2⟩ := hj (j + 1) (by simpa using hj')
        exact ⟨ps2, by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hp2, by simpa using hP2⟩
      exact h0.grow hg
    rw [hpsw]
    -- the next variant, from a state a declined variant left
    have next : ∀ (m2 : Mem) (a2 : AState),
        StageC dn vis fe env m2 a2 → L.Stubs.CrOK m2 → IWGrow m m2 → CoreStep env fe a a2 →
        RefE (CoreStubsE p) (checkOfListLoopE.j1 p k vis c v iso so sl vo vl m2)
          (checkOfListLoop V fe (decI c) (decE v) (iso != 0) ss rest) a2
          (fun w _ a' => PinPost dn vis fe env m a w.2 a') := by
      intro m2 a2 hC2 hCr2 hG2 c02
      rw [checkOfListLoopE.j1.arm1]
      exact (ih restP (vo + 1) (vl - 1) k hk' m2 a2 hC2 hCr2 (hrestI m2 hG2)
        (ConRon.Bridge.PinsDenote.mono c02.ext _ _ hrestP) (ConRon.Bridge.denoteN_ext hn c02.ext)
        (ConRon.Bridge.denote_ext hvd c02.ext) (hs.grow hG2)
        (ConRon.Bridge.StmtsDenote.mono c02.ext _ _ hsd)).mono
        fun _ _ _ hR => ⟨hR.stage, hG2.trans hR.grow, c02.ext.trans hR.ext, by rw [hR.pins, c02.pins]⟩
    simp only [checkOfListLoop]
    -- the variant's proofs
    refine RefE.onlySim (fun _ => checkOfListLoopE.k_of_list_proofs_of.none ..) (fun _ _ h => h)
      fun r1 m1 h1 => ?_
    obtain ⟨e1, hsl1⟩ := ofListProofsOf_call hX hP hS.iw h1
    rw [checkOfListLoopE.k_of_list_proofs_of.arm1, e1]
    have hCr1 : L.Stubs.CrOK m := e1 ▸ hkp.call (im_mem _ rfl) h1 hCr
    -- substituted
    refine RefE.bindLift (fun _ => checkOfListLoopE.k_of_list_proofs_at.none ..) fun r2 m2 h2 => ?_
    rw [checkOfListLoopE.k_of_list_proofs_at.arm1]
    obtain ⟨x2, a2, hrun2, hS2, hg2, hd2⟩ :=
      ofListProofsAt_ref hX hsA hc hv _ _ _ k m a r2 m2 ⟨hS, hsl1⟩ h2
    have hCr2 := hkp.call (im_mem _ rfl) h2 hCr1
    obtain ⟨hi2, hsp⟩ := ConRon.Bridge.ofListProofsAt_run _ _ hC.check.state hC.check.pins hn hvd
      (ConRon.Bridge.ofListProofsOf_denote hq0 hiso) hrun2
    have c2 := ConRon.Bridge.CoreStep.of_istep hC.check hi2
    have hC2 := StageC.of_core hC hS2 (callW_leafFrame hcl (leaf_mem _ (by decide)) h2) c2
    refine ⟨_, _, hrun2, ?_⟩
    unfold decRL at hd2
    simp only [L.getD_zero, show (0 + 1 : Nat) = 1 from rfl, L.getD_one] at hd2
    -- the guard
    have hP2 := PinSetR.grow hP hg2
    have hq2 := (ConRon.Bridge.PinsDenote.mono c2.ext [ip] [psP] ⟨hq0, trivial⟩).1
    have hsd2 := ConRon.Bridge.StmtsDenote.mono c2.ext _ _ hsd
    refine RefE.bindLift (fun _ => checkOfListLoopE.k_of_list_pin_guard.none ..) fun r3 m3 h3 => ?_
    obtain ⟨x3, a3, hrun3, hC3, c3, hg3, hd3⟩ := olpgC hX hlg hcl hkp hcrf h3 hC2 hCr2
      (hs.grow hg2) hd2.1 hd2.2 hsd2 hsp hP2 hq2 hiso
    have hCr3 := hkp.call (im_mem _ rfl) h3 hCr2
    obtain ⟨-, hx3⟩ := ConRon.Bridge.ofListPinGuard_run hC2.check hq2 hiso hsd2 hsp hrun3
    have c03 := c2.trans c3
    have hG3 : IWGrow m m3 := hg2.trans hg3
    refine ⟨_, _, hrun3, ?_⟩
    by_cases z3 : r3.headD 0 = 0
    · rw [checkOfListLoopE.k_of_list_pin_guard.arm2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z3,
        decW0B_false hd3 z3]
      exact RefE.ite_neg (by simp) (next m3 a3 hC3 hCr3 hG3 c03)
    rw [checkOfListLoopE.k_of_list_pin_guard.arm1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z3]
    have hx3t := decW0B_true hd3 z3
    rw [hx3t]
    refine RefE.ite_pos rfl ?_
    have hpg : ConLeche.ofListPinGuard env nm vE psP = true := by rw [← hx3, hx3t]
    -- the attempt
    have h4R := coa_ref hX hlg hq hcl hkp henv (iso := iso) (so := so) (sl := sl) hvf hk' hC3 hCr3
      (hs.grow hG3) (by rw [decHL_grow hg3 hd2.2]; exact hd2.1) (Nat.le_trans hd2.2 hg3.iw)
      (PinSetR.grow hP2 hg3)
      (ConRon.Bridge.PinsDenote.mono c3.ext [ip] [psP] ⟨hq2, trivial⟩).1 hiso
      (ConRon.Bridge.StmtsDenote.mono c3.ext _ _ hsd2)
      (ConRon.Bridge.denoteEList_ext c3.ext _ _ hsp) hpg
    refine RefE.bindE (fun _ => checkOfListLoopE.k_check_of_list_certs_at.none ..) id h4R
      fun ⟨r4, m4⟩ x4 a4 _ hR4 => ?_
    by_cases z4 : r4 ≠ 0
    · rw [checkOfListLoopE.k_check_of_list_certs_at.arm1 _ _ _ _ _ _ _ _ _ _ _ _ z4,
        decW0B_true hR4.res (by simpa using z4)]
      exact RefE.ite_pos rfl (RefE.ret rfl ⟨hR4.stage, hG3.trans hR4.grow,
        (c03.trans hR4.core).ext, by rw [(c03.trans hR4.core).pins]⟩)
    have z4' : r4 = 0 := by simpa using z4
    rw [checkOfListLoopE.k_check_of_list_certs_at.arm2 _ _ _ _ _ _ _ _ _ _ _ _ z4',
      decW0B_false hR4.res (by simpa using z4')]
    exact RefE.ite_neg (by simp) (next m4 a4 hR4.stage hR4.cr (hG3.trans hR4.grow)
      (c03.trans hR4.core))

/-- **`check_of_list_loop` refines `checkOfListLoop` under `StageC`, both outcomes**, read through
its call (`loopE_ref` on its unified model; the errors' claims under `VerdictCtx`). -/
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
      RefE (VerdictCtx p) (callE p k "check_of_list_loop" [vis, c, v, iso, so, sl, vo, vl] m)
        (checkOfListLoop V fe (decI c) (decE v) (iso != 0) ss ips) a
        (fun w _ a' => PinPost dn vis fe env m a w.2 a') := by
  intro ips psPs vo vl k hk m a hC hCr hI hpd hn hvd hiso hs hsd
  refine RefE.mono (L.Ind.RefE.ofCallE (checkOfListLoop_specE p hX.lCheckOfListLoop
      hX.lCheckOfListCertsAt hX.lCheckTypePins hX.lCheckTeleCerts k ⟨m, Locals.init []⟩ vis c v iso
      so sl vo vl) (fun hG => hG.nv)
      (R := fun w _ a' => PinPost dn vis fe env m a w.2 a') ?_)
    (fun w y a' h => by obtain ⟨s', hs', -, hR⟩ := h; rw [← hs']; exact hR)
  exact RefE.weakenG (fun hG => hG.core) (loopE_ref hX hlg hq hcl hkp hcrf hsA henv c v iso so sl
    hc hv hvf ss hiso ips psPs vo vl k hk m a hC hCr hI hpd hn hvd hs hsd)

end loop

end L.Ind
