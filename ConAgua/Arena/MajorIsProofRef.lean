module

public import ConAgua.Arena.DefEqStuckUnit
public import ConAgua.Arena.IotaCase3Ref
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import ConAgua.Checker.NoVerdictTree
import all ConAgua.Arena.WhnfIota
import all ConAgua.Arena.DefEq
import ConAgua.Arena.RecLayout.CIDec
import ConAgua.Arena.RecLayout.RuleDec
import ConAgua.Arena.RecLayout.CapsDec
import ConAgua.Arena.RefWalk

@[expose] public section

/-!
# Is the major premise a proof? `rules_never_zero`, `major_is_proof` (con-leche task #658)

`rules_never_zero(vis, ro, rc)` (two rules, or the family of the one rule's constructor records a sort
that is never zero) by its generated model `rnzW` and the run lemma `rnz_ok`; `major_is_proof(mode, vis, d,
ro, rc, x)` by its unified model `mipE` (`is_prop_type` inlined through `iptE`) and `mip_ref`, both
outcomes: the errors are the `infer_io` slot's and `is_prop_type`'s (`ipt_ref'`).
-/

open ConRon.Arena
open Std.WP
open scoped Lean.Order

set_option experimental.vcgen true

namespace L.Arena

/-! ## `rules_never_zero(vis, ro, rc)` -/

/-- **`rules_never_zero`'s model**: one `env_find`, one `ctor_family`, the family record's word. -/
l_model rnzW_spec (p : Prog) (hp : p.lookup "rules_never_zero" = some rulesNeverZeroL)
  fns [hp ↦ rnzW list]
  specs [callW_spec p n "env_find", callW_spec p n "ctor_family"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specT, evalE_tld, tld, evalE_tagE, evalE_idxAE, evalE_idxGE]

/-- **`rules_never_zero` as a run**: the memory unchanged; the answer is the twin's
`rulesNeverZero` at the decoded rule slice `(ro, rc)`. -/
@[refines ConRon.Arena.rulesNeverZero]
theorem rnz_ok (p : Prog) (hp : IotaProg' p) {n : Nat} {dn : NIdx → Option ConLeche.Name} {m : Mem}
    {a : AState} {vis : Word} {fe : IFEnv} {M : ModeMaps} {eb : Word} (hS : CoreS dn m a vis fe M eb)
    {ro rc : Word} {rules : List IRecRule} (hr : decRules (erecP m) ro.toNat rc.toNat = some rules)
    {r : List Word} {m' : Mem} (h : rnzW p n m vis ro rc = some (r, m')) :
    m' = m ∧ decBool r = rulesNeverZero fe rules := by
  cases n with
  | zero => simp [rnzW] at h
  | succ n =>
  simp only [rnzW] at h
  have hlen := decRules_length hr
  by_cases hc0 : rc = 0
  · rw [ite_eq_left hc0] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    subst hc0
    have : rules = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    subst this
    exact ⟨rfl, rfl⟩
  rw [ite_eq_right hc0] at h
  have hpos : 0 < rc.toNat := by
    have : rc.toNat ≠ 0 := fun e => hc0 (UInt64.toNat_inj.mp (by simpa using e))
    omega
  obtain ⟨rl, rest, rfl⟩ : ∃ rl rest, rules = rl :: rest := by
    cases rules with
    | nil => simp at hlen; omega
    | cons rl rest => exact ⟨rl, rest, rfl⟩
  by_cases hc1 : rc ≠ 1
  · rw [ite_eq_left hc1] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases rest with
    | nil => exact absurd (UInt64.toNat_inj.mp (by simpa using hlen.symm)) hc1
    | cons rl' rest => exact ⟨rfl, by simp [rulesNeverZero, decBool]⟩
  rw [ite_eq_right hc1] at h
  obtain rfl : rest = [] := by
    have h1 : rc = 1 := Classical.not_not.mp hc1
    subst h1
    exact List.eq_nil_of_length_eq_zero (by simpa using hlen)
  have hrl : decRule (erecP m) ro.toNat = some rl := by
    have := (decRules_get hr).2 0 hpos
    simpa using this
  obtain ⟨hlt, hctor, -⟩ := decRule_rd (erRdOK m) hrl
  rcases c4 : callW p n "env_find" [erRd m ro, vis] m with _ | ⟨r₄, m₄⟩
  · rw [show rdW (m.arr64 (tierA EREC (ro >>> 40))) (ro &&& 1099511627775) = erRd m ro from rfl, c4] at h
    simp [rnzW.k_env_find] at h
  rw [show rdW (m.arr64 (tierA EREC (ro >>> 40))) (ro &&& 1099511627775) = erRd m ro from rfl, c4] at h
  obtain ⟨t₄, ht₄, hm₄, -, hfind, hdec⟩ := triple_of_callW
    (envFind_refines p hp.envrow hp.baserow hp.envfind n ⟨m, Locals.init []⟩ vis _ hS.env hlt) c4
  have e4 : m = m₄ := hm₄.symm.trans ht₄
  subst e4
  by_cases h0 : r₄.headD 0 = 0
  · rw [rnzW.k_env_find.arm1 _ _ _ _ _ h0] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hnone : fe.find? rl.ctor = none := by
      rw [hctor, hfind]; simp only [envFound, h0, ↓reduceIte]
    exact ⟨rfl, by simp [rulesNeverZero, hnone, decBool]⟩
  obtain ⟨ci, hci4⟩ := hdec h0
  have hf' : fe.find? rl.ctor = some ci := by
    rw [hctor, hfind]; simp only [envFound, h0, ↓reduceIte]; exact hci4
  have hsp := decCI_splitE hci4
  by_cases k4 : erRd m (r₄.tail.headD 0) ≠ 4
  · rw [rnzW.k_env_find.eq_2, ite_eq_right h0, ite_eq_left (by simpa [erRd] using k4)] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    simp only [rulesNeverZero, hf']
    cases ci <;> first | exact absurd rfl (hsp.2.2.2.2.2 k4 _ _ _ _) | rfl
  rw [rnzW.k_env_find.eq_2, ite_eq_right h0, ite_eq_right (by simpa [erRd] using k4)] at h
  obtain ⟨cv, np, nf, fam, rfl, -⟩ := hsp.2.2.2.2.1 (Classical.not_not.mp k4)
  obtain ⟨-, -, -, -, hfam, hfamlt⟩ := decCI_ctorInfo_rd (erRdOK m) hci4
  rw [show rdW (m.arr64 (tierA EREC ((r₄.tail.headD 0 + CI.ctorInduct) >>> 40)))
      (r₄.tail.headD 0 + CI.ctorInduct &&& 1099511627775) = erRd m (r₄.tail.headD 0 + CI.ctorInduct)
      from rfl] at h
  rcases c5 : callW p n "ctor_family" [vis, erRd m (r₄.tail.headD 0 + CI.ctorInduct)] m with _ | ⟨r₅, m₅⟩
  · rw [c5] at h; simp [rnzW.k_ctor_family] at h
  rw [c5] at h
  obtain ⟨t₅, ht₅, -, hW⟩ := triple_of_callW
    (ctorFamily_spec p hp.ctorFamily n ⟨m, Locals.init []⟩ vis _) c5
  obtain ⟨e5, hnone, hsome⟩ := cfam_ok p hp hS hfamlt hW
  have em : m = m₅ := e5.symm.trans ht₅
  subst em
  by_cases f0 : r₅.headD 0 = 0
  · rw [rnzW.k_ctor_family.eq_2, ite_eq_left f0] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    simp only [rulesNeverZero, hf', hfam, hnone f0]
    rfl
  rw [rnzW.k_ctor_family.eq_2, ite_eq_right f0] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨cvT, caps, hcf, hciT, -⟩ := hsome f0
  obtain ⟨-, -, hnz, -⟩ := decCI_indInfo_rd (erRdOK m) hciT
  refine ⟨rfl, ?_⟩
  simp only [rulesNeverZero, hf', hfam, hcf, hnz]
  simp only [erRd] at hnz ⊢
  split <;> simp_all [decBool]

/-! ## `major_is_proof(mode, vis, d, ro, rc, x)` -/

/-- **`major_is_proof`'s unified model** (`is_prop_type` through its unified model, the readers
lifted). -/
l_model mipE_spec (p : Prog) (hf : p.lookup "major_is_proof" = some majorIsProofL) (hc : CertProg p)
  fns [hf ↦ mipE list]
  specs [callW_spec p n "rules_never_zero", callW_spec p n "not_proof_fast",
    callW_spec p n "is_proof_fast", iptE_spec p hc n]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE] unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

end L.Arena

namespace L.Arena

/-- **`major_is_proof` refines `majorIsProof`, both outcomes**: the errors are the `infer_io` slot's
and `is_prop_type`'s (`ipt_ref'`). The type `is_prop_type` is given is the major's io-inferred type,
as the twin's: `isPropType` infers its argument's type, so this asks whether the major is a proof. -/
theorem mip_ref (p : Prog) (hp : IotaProg' p) (hq : StuckProg p) (hd : DefeqCallees p) (hden : CoreDen)
    (hlvc : LvlCacheProg p) (n : Nat) (hk : KnotUpTo p n) (F : Nat) (s₀ : St) (a₀ : AState)
    (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv) (M : ModeMaps)
    (eb mode d ro rc x : Word) (rules : List IRecRule) (hF : n ≤ F) (hn : n ≤ 2 ^ 62)
    (hs : SlotPre s₀ a₀ dn vis fe M eb mode) (hx : HW x)
    (hr : decRules (erecP s₀.mem) ro.toNat rc.toNat = some rules) :
    RefE (KnotUpToE p n) (mipE p (n + 1) s₀.mem mode vis d ro rc x)
      (majorIsProof (coreKnot (decMode mode) (decEager mode) fe id F) fe d.toNat rules (decE x)) a₀
      (CorePost decBool dn s₀.mem vis fe M eb ResH) := by
  have hK := hk n (Nat.le_refl _)
  simp only [mipE]
  unfold majorIsProof
  rcases c0 : callW p n "rules_never_zero" [vis, ro, rc] s₀.mem with _ | ⟨r0, m0⟩
  · rw [liftE_none]; simp only [mipE.k_rules_never_zero]; exact RefE.of_cls0 (by simp)
  rw [liftE_some]
  obtain ⟨t0, ht0, -, hW0⟩ := triple_of_callW
    (rnzW_spec p hp.rulesNeverZero n ⟨s₀.mem, Locals.init []⟩ vis ro rc) c0
  obtain ⟨e0, hb0⟩ := rnz_ok p hp hs.rel hr hW0
  have em : s₀.mem = m0 := e0.symm.trans ht0
  subst em
  simp only [mipE.k_rules_never_zero]
  by_cases g0 : r0.headD 0 ≠ 0
  · rw [ite_eq_left g0]
    have hz : rulesNeverZero fe rules = true := by rw [← hb0]; exact L.Arena.decBool_true_of g0
    rw [ite_eq_left hz]
    exact RefE.ret rfl (CorePost.ret hs.rel rfl hw0)
  rw [ite_eq_right g0]
  have hz : rulesNeverZero fe rules = false := by
    rw [← hb0]; exact L.Arena.decBool_false_of (by simpa using g0)
  rw [ite_eq_right (by simp [hz])]
  refine RefE.bind_callW (fun _ => rfl) (hd.notProofFast n s₀ a₀ dn vis fe M eb x
      hs.rel hx) fun r₁ m₁ _ h₁ => RefE.after_core (w := id) h₁ fun M₁ hS₁ _ => ?_
  dsimp only [mipE.k_not_proof_fast]
  by_cases g1 : r₁.headD 0 ≠ 0
  · rw [ite_eq_left g1, L.Arena.decBool_true_of g1]
    exact RefE.ret rfl (CorePost.ret hS₁ rfl hw0)
  rw [ite_eq_right g1, L.Arena.decBool_false_of (by simpa using g1)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine RefE.bind_callW (fun _ => rfl) (hd.isProofFast n ⟨m₁, Locals.init []⟩ _ dn vis fe M₁ eb x
      hS₁ hx) fun r₂ m₂ _ h₂ => RefE.after_core (w := id) h₂ fun M₂ hS₂ _ => ?_
  dsimp only [mipE.k_is_proof_fast]
  by_cases g2 : r₂.headD 0 ≠ 0
  · rw [ite_eq_left g2, L.Arena.decBool_true_of g2]
    exact RefE.ret rfl (CorePost.ret hS₂ rfl hw1)
  rw [ite_eq_right g2, L.Arena.decBool_false_of (by simpa using g2)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hs₂ : SlotPre ⟨m₂, Locals.init []⟩ _ dn vis fe M₂ eb mode := ⟨hS₂, hs.mode4, hs.eb_mode⟩
  refine RefE.bind_callE (fun _ => rfl) (hK.inferIO F _ _ dn vis fe M₂ eb mode d x hF hn hs₂ hx)
    (fun (hkE : KnotUpToE p n) => (hkE n (Nat.le_refl _)).inferIO F _ _ dn vis fe M₂ eb mode d x hF hn
      hs₂ hx)
    fun r₃ m₃ _ h₃ => RefE.after_core (w := id) h₃ fun M₃ hS₃ _ => ?_
  dsimp only [mipE.k_infer_io]
  have hs₃ : SlotPre ⟨m₃, Locals.init []⟩ _ dn vis fe M₃ eb mode := ⟨hS₃, hs.mode4, hs.eb_mode⟩
  rw [← bind_pure (isPropType _ _ _)]
  cases n with
  | zero => rw [iptE.eq_1]; exact RefE.of_cls0 (e := .outOfFuel) rfl
  | succ N =>
  refine RefE.bindE (fun _ => rfl) (fun hG => hG.mono (Nat.le_succ N))
    (ipt_ref' p hq hden hlvc N (hk.mono (Nat.le_succ N)) F _ _ dn vis fe M₃ eb mode d _ (by omega)
      (by omega) hs₃ h₃.resOk) fun v y a₄ _ hQ => ?_
  exact RefE.ret rfl ⟨hQ.after, hQ.res, hQ.valid⟩

/-- **`major_is_proof` refines `majorIsProof`** (`mip_ref`'s ok half). -/
@[refines ConRon.Arena.majorIsProof]
theorem majorIsProof_refines' (p : Prog) (hp : IotaProg' p) (hq : StuckProg p) (hd : DefeqCallees p)
    (hden : CoreDen) (hlvc : LvlCacheProg p) : MajorIsProofOK p :=
  fun n hk F hnF hn62 s₀ a₀ dn vis fe MM eb mode d ro rc x rules hS hm4 hebm hx hr =>
    RefE.coreSpec (mipE_spec p hp.majorIsProof hq.toCertProg (n + 1) s₀ mode vis d ro rc x)
      (mip_ref p hp hq hd hden hlvc n hk F s₀ a₀ dn vis fe MM eb mode d ro rc x rules hnF hn62
        ⟨hS, hm4, hebm⟩ hx hr)

/-- **`MajorIsProofE`**: `major_is_proof`'s verdicts are the `infer_io` slot's and `is_prop_type`'s
(`mip_ref`'s error half). -/
theorem majorIsProofE_of (p : Prog) (hp : IotaProg' p) (hq : StuckProg p) (hd : DefeqCallees p)
    (hden : CoreDen) (hlvc : LvlCacheProg p) (hnv : closedNV p L.Checker.nvFns = true) :
    MajorIsProofE p :=
  fun n hk hkE F hnF hn62 s₀ a₀ dn vis fe MM eb mode d ro rc x rules hS hm4 hebm hx hr =>
    RefE.coreSpecE (mipE_spec p hp.majorIsProof hq.toCertProg (n + 1) s₀ mode vis d ro rc x) hnv hkE
      (mip_ref p hp hq hd hden hlvc n hk F s₀ a₀ dn vis fe MM eb mode d ro rc x rules hnF hn62
        ⟨hS, hm4, hebm⟩ hx hr)

end L.Arena
