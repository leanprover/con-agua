module

public import ConAgua.Arena.DefEqStuck
public import ConAgua.Arena.DefEqRecEtaModels
public import ConAgua.Arena.WhnfCoreAppLoop
import ConAgua.Arena.DefEqStuckShape
public import ConAgua.Arena.DefEqStuckCert
import ConAgua.Arena.WhnfCoreRefine
import ConAgua.Arena.DefEqStuckEta
import ConAgua.Arena.IndRecRead
import ConAgua.Arena.IndView
import ConAgua.Arena.RefWalk
import ConAgua.Arena.WhnfSpine
import ConAgua.Arena.InferBodySpine
import ConAgua.Arena.DerRel
import ConAgua.Arena.Abs1Refine
import ConAgua.Arena.DeclNatBase
import ConAgua.Arena.CoreWalks
import ConAgua.Arena.InferLeaves
import ConAgua.Arena.RecLayout.CIDec
import ConAgua.Arena.RecLayout.RuleDec
import ConAgua.L.WordOff

@[expose] public section

/-!
# Recursor η refines the twin's (con-leche #632, lean4#15374)

`rec_major_eta`, `rec_eta_partial`, `iota_rec_spine`, `rec_eta_tele`, `rec_eta_cert` against
`recMajorEta`, `recEtaPartial`, `iotaRecSpine`, `recEtaTele`, `recEtaCert`: one refinement per
function for both outcomes (`RefE` over its unified model, `DefEqRecEtaModels.lean`). The errors
are the knot's slots' and `iota_rec_at`'s (`RecEtaG`).
-/

open ConRon.Arena
open Std.WP
open scoped Lean.Order

set_option experimental.vcgen true

namespace L.Arena

/-! ## `rec_major_eta` -/

/-- **`rec_major_eta` refines `recMajorEta`, both outcomes** (`q` the recursor's record; the
errors are its callees' class-`0` failures): two lookups, no walk. -/
theorem rme_ref (p : Prog) (hq : StuckProg p) {G : Prop} (n : Nat) (m : Mem) (a₀ : AState)
    {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv} {M : ModeMaps} {eb : Word}
    (hS : CoreS dn m a₀ vis fe M eb) (q : Word) {cv : IConstantVal} {mI rP : Nat} {isK : Bool}
    {rules : List IRecRule} (hci : decCI (erecP m) q.toNat = some (.recInfo cv mI rP isK rules)) :
    RefE G (rmeE p n m vis q) (pure (recMajorEta fe rules) : AM Bool) a₀
      (ReadPost decBool ResH m a₀) := by
  cases n with
  | zero => exact RefE.of_cls0 (e := .outOfFuel) rfl
  | succ n =>
  simp only [rmeE, L.Ind.erRd_foldN]
  have hl : RefE G (.ok ([0], m) : Except Err (List Word × Mem)) (pure false : AM Bool) a₀
      (ReadPost decBool ResH m a₀) := RefE.ret rfl ⟨rfl, rfl, rfl, hw0⟩
  obtain ⟨-, -, -, -, -, hrs⟩ := decCI_recInfo_rd (erRdOK m) hci
  have hlen := decRules_length hrs
  by_cases h1 : erRd m (q + CI.recRulesLen) ≠ 1
  · erw [ite_eq_left h1]
    have hne : rules.length ≠ 1 := fun h =>
      h1 (UInt64.toNat_inj.mp (by rw [← hlen, h]; rfl))
    have : recMajorEta fe rules = false := by
      unfold recMajorEta
      rcases rules with _ | ⟨x, _ | ⟨y, t⟩⟩
      · rfl
      · exact absurd rfl hne
      · rfl
    rw [this]; exact hl
  erw [ite_eq_right h1]
  have h1' : erRd m (q + CI.recRulesLen) = 1 := Classical.not_not.mp h1
  obtain ⟨rl, rfl⟩ : ∃ rl, rules = [rl] := by
    rw [h1'] at hlen
    match rules, hlen with
    | [rl], _ => exact ⟨rl, rfl⟩
  have hd := (decRules_get hrs).2 0 (by rw [h1']; decide)
  simp only [Nat.mul_zero, Nat.add_zero, List.getElem?_cons_zero] at hd
  obtain ⟨w, hw, hwlt, hctor⟩ := decRule_ctorR hd
  have hwr : erRd m (erRd m (q + CI.recRulesOff) + Rule.ctor) = w := by
    rw [show erRd m (q + CI.recRulesOff) + Rule.ctor = erRd m (q + CI.recRulesOff) by
      simp [Rule.ctor]]
    exact (erRdOK m).rd _ _ hw
  rw [hwr]
  unfold recMajorEta
  dsimp only
  rw [hctor]
  refine RefE.onlySim (fun _ => rfl) (fun _ _ h => envFind_callW hq.leaf.core hS.env hwlt h)
    fun r₃ m₃ ⟨e3, hfind, hfound⟩ => ?_
  subst m₃
  dsimp only [rmeE.k_env_find]
  by_cases h0 : r₃.headD 0 = 0
  · rw [ite_eq_left h0]
    have hnone : fe.find? (decI w) = none := by rw [hfind]; simp only [envFound, h0, ↓reduceIte]
    rw [hnone]; exact hl
  rw [ite_eq_right h0]
  obtain ⟨ci, hci'⟩ := hfound h0
  have hfind' := find_of_found hfind h0 hci'
  have hctorR := L.Arena.decCI_ctorR (erRdOK _) hci'
  rw [hfind']
  by_cases h4 : erRd m (r₃.tail.headD 0) ≠ 4
  · erw [ite_eq_left h4]
    rcases ci with _ | _ | _ | _ | ⟨cv, np, nf, fam⟩ | _ | _ <;> try exact hl
    exact absurd rfl (hctorR.2 h4 cv np nf fam)
  erw [ite_eq_right h4]
  obtain ⟨cvc, hci_eq, hfw⟩ := hctorR.1 (by simpa using h4)
  rw [hci_eq]
  simp only [L.Ind.erRd_foldN] at *
  refine RefE.onlySim (fun _ => rfl) (fun _ _ h => envFind_callW hq.leaf.core hS.env hfw h)
    fun r₄ m₄ ⟨e4, hfind4, hfound4⟩ => ?_
  subst m₄
  dsimp only [rmeE.k_env_find_2]
  by_cases g0 : r₄.headD 0 = 0
  · rw [ite_eq_left g0]
    have hnone : fe.find? (decI (erRd m (r₃.tail.headD 0 + CI.ctorInduct))) = none := by
      rw [hfind4]; simp only [envFound, g0, ↓reduceIte]
    rw [hnone]; exact hl
  rw [ite_eq_right g0]
  obtain ⟨ci4, hci4⟩ := hfound4 g0
  have hfind4' := find_of_found hfind4 g0 hci4
  have hind := decCI_indK (erRdOK _) hci4
  rw [hfind4']
  by_cases g3 : erRd m (r₄.tail.headD 0) ≠ 3
  · erw [ite_eq_left g3]
    rcases ci4 with _ | _ | _ | _ | _ | _ | _ <;> try exact hl
    all_goals exact absurd rfl (hind.2 g3 _ _)
  erw [ite_eq_right g3]
  obtain ⟨cvT, caps, rfl⟩ := hind.1 (by simpa using g3)
  have heta := (decCI_indCaps (erRdOK m) hci4).eta
  simp only
  rw [heta]
  refine RefE.ret rfl ⟨rfl, rfl, ?_, ?_⟩
  · simp only [decBool, List.headD_cons, L.Ind.erRd_foldN]
    by_cases hc : erRd m (r₄.tail.headD 0 + (CI.indCaps + Caps.eta)) = 0
    · simp only [hc, ne_eq, not_true_eq_false, ↓reduceIte]
    · simp only [ne_eq, hc, not_false_eq_true, ↓reduceIte]
      exact (bne_iff_ne.mpr hc).trans (by decide)
  · unfold ResH; simp only [List.headD_cons]; split
    · exact hw1
    · exact hw0


/-! ## `rec_eta_partial` -/

/-- **`rec_eta_partial` refines `recEtaPartial`, both outcomes** (the errors are aborts and the
callees' class-`0` failures): the head's stored recursor, the spine's count, then K or
`rec_major_eta`. -/
theorem rep_ref (p : Prog) (hq : StuckProg p) {G : Prop} (n : Nat) (m : Mem) (a₀ : AState)
    {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv} {M : ModeMaps} {eb : Word}
    (hS : CoreS dn m a₀ vis fe M eb) (e : Word) (he : HW e) :
    RefE G (repE p n m vis e) (recEtaPartial fe (decE e)) a₀
      (CorePost decOptNat dn m vis fe M eb (fun _ => True)) := by
  have hR := hS.arena.base
  have hA0 : CoreAfter dn m m a₀ vis fe M eb := ⟨M, hS, KeptAll.refl _ _, StackKept.refl _⟩
  have hl : ∀ (T : AM (Option Nat)), T.run a₀ = .ok (none, a₀) →
      RefE G (.ok ([0, 0], m) : Except Err (List Word × Mem)) T a₀
        (CorePost decOptNat dn m vis fe M eb (fun _ => True)) :=
    fun T hT => RefE.ret hT ⟨hA0, rfl, trivial⟩
  cases n with
  | zero => exact RefE.of_cls0 (e := .outOfFuel) rfl
  | succ n =>
  simp only [repE]
  refine RefE.onlySim (fun _ => rfl) (fun _ _ h => getAppFn_callW hq.leaf hR he h)
    fun r₁ m₁ hx => ?_
  obtain ⟨e1, hh, hgaf⟩ := hx
  rw [e1]
  dsimp only [repE.k_get_app_fn]
  unfold recEtaPartial
  refine RefE.bind_right hgaf ?_
  generalize r₁.headD 0 = h at hh hgaf ⊢
  by_cases h3 : tagW h ≠ 3
  · rw [ite_eq_left h3, decE_tag_const_beq _ hh]
    simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact hl _ (by rfl)
  rw [ite_eq_right h3]
  have h3' : tagW h = 3 := by simpa using h3
  refine RefE.abort0 (by decide) fun hsc => ?_
  refine RefE.abort0 (by decide) fun hcc => ?_
  have hvo : viewOK m h CONST := ⟨hsc, by simpa using hcc⟩
  obtain ⟨hv, hnw, -⟩ := L.Ind.view_const_f m a₀ hR h hh hvo h3'
  rw [decE_tag_const_beq _ hh]
  simp only [h3', decide_true, ↓reduceIte]
  refine RefE.bind_right (view_run _ _ _ hv) ?_
  generalize tfld m CONST (tierW h) (idxW h) 0 = c at hnw hv ⊢
  simp only
  refine RefE.onlySim (fun _ => rfl) (fun _ _ h => envFind_callW hq.leaf.core hS.env hnw h)
    fun r₂ m₂ hx => ?_
  obtain ⟨e2, hfind, hfound⟩ := hx
  rw [e2]
  dsimp only [repE.k_env_find]
  by_cases h0 : r₂.headD 0 = 0
  · rw [ite_eq_left h0]
    have hnone : fe.find? (decI c) = none := by rw [hfind]; simp only [envFound, h0, ↓reduceIte]
    rw [hnone]; exact hl _ (by rfl)
  rw [ite_eq_right h0]
  obtain ⟨ci, hci⟩ := hfound h0
  have hfind' := find_of_found hfind h0 hci
  have hrec := decCI_rec_rd (erRdOK _) hci
  rw [hfind']
  simp only [L.Ind.erRd_foldN] at *
  by_cases h5 : erRd m (r₂.tail.headD 0) ≠ 5
  · erw [ite_eq_left h5]
    rcases ci with _ | _ | _ | _ | _ | _ | _ <;> try exact hl _ (by rfl)
    all_goals exact absurd rfl (hrec.2 h5 _ _ _ _ _)
  erw [ite_eq_right h5]
  obtain ⟨cvr, rules, hci_eq, -, -⟩ := hrec.1 (by simpa using h5)
  rw [hci_eq] at hci ⊢
  simp only
  refine RefE.bindLift (fun _ => rfl) fun r₃ m₃ c₃ => ?_
  obtain ⟨e₃, hnum⟩ := aca_callW hq.ctor hR he c₃
  have e₃' := e₃.symm
  subst e₃'
  refine ⟨_, _, hnum, ?_⟩
  dsimp only [repE.k_app_count_at]
  generalize erRd m (r₂.tail.headD 0 + CI.recMajor) = mi
  generalize hkw : erRd m (r₂.tail.headD 0 + CI.recIsK) = kw
  generalize r₃.headD 0 = cnt
  by_cases hlt : mi < cnt
  · have hn' : ¬ cnt.toNat ≤ mi.toNat := by rw [UInt64.lt_iff_toNat_lt] at hlt; omega
    rw [ite_eq_left hlt, ite_eq_right hn']
    exact hl _ (by rfl)
  have hp' : cnt.toNat ≤ mi.toNat := by rw [UInt64.lt_iff_toNat_lt] at hlt; omega
  rw [ite_eq_right hlt, ite_eq_left hp']
  refine RefE.abort0 (by decide) fun hov => ?_
  have hle : cnt.toNat ≤ mi.toNat := by rw [UInt64.lt_iff_toNat_lt] at hlt; omega
  have hmi1 : (mi + 1).toNat = mi.toNat + 1 := L.toNat_add_one_of_ne _ hov
  have hval : (mi + 1 - cnt).toNat = mi.toNat + 1 - cnt.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), hmi1]
  have hret : ∀ (m' : Mem), CoreAfter dn m m' a₀ vis fe M eb →
      CorePost decOptNat dn m vis fe M eb (fun _ => True) ([1, mi + 1 - cnt], m')
        (some (mi.toNat + 1 - cnt.toNat)) a₀ := fun m' hA =>
    ⟨hA, by simp [decOptNat, hval], trivial⟩
  by_cases hk : kw ≠ 0
  · rw [ite_eq_left hk]
    have : (kw != 0) = true := bne_iff_ne.mpr hk
    rw [this]
    exact RefE.ret rfl (hret m hA0)
  rw [ite_eq_right hk]
  have : (kw != 0) = false := by simpa using hk
  rw [this]
  simp only [Bool.false_eq_true, ↓reduceIte]
  show RefE G _ (pure (recMajorEta fe rules) >>= fun b =>
    if b = true then pure (some (mi.toNat + 1 - cnt.toNat)) else pure none) a₀ _
  refine RefE.bindE (K := repE.k_rec_major_eta p _ _) (fun _ => rfl) (fun hg => hg)
    (rme_ref p hq n m a₀ hS (r₂.tail.headD 0) hci) fun v y a₁ hr hQ => ?_
  obtain ⟨r₄, m₄⟩ := v
  obtain ⟨e4, ha1, hy, -⟩ := hQ
  simp only at e4 hy
  have e4' := e4.symm
  have ha1' := ha1.symm
  subst e4' ha1' hy
  dsimp only [repE.k_rec_major_eta]
  by_cases g : r₄.headD 0 = 0
  · rw [ite_eq_left g, decBool_false_of g]
    exact hl _ (by rfl)
  rw [ite_eq_right g, decBool_true_of g]
  exact RefE.ret rfl (hret m hA0)

/-! ## What recursor η's errors claim from -/

/-- **What recursor η's errors claim from**: the knot's slots, `iota_rec_at`'s claim (through
`whnf_app_iota`), the verdict closure. -/
structure RecEtaG (p : Prog) (n : Nat) : Prop where
  knot : KnotUpToE p n
  iota : IotaRecAtE p
  nv : closedNV p L.Checker.nvFns = true

theorem RecEtaG.mono {p : Prog} {n n' : Nat} (h : RecEtaG p n) (hn : n' ≤ n) : RecEtaG p n' :=
  ⟨h.knot.mono hn, h.iota, h.nv⟩

theorem RecEtaG.app {p : Prog} {n : Nat} (h : RecEtaG p n) : AppG p n := ⟨h.knot, h.iota, h.nv⟩

/-! ## `mk_lam` under `CoreS` -/

/-- **`mk_lam` refines `internLamE` under `CoreS`** (a run). -/
theorem mkLam_core {p : Prog} (hp : AbsProg p) {n : Nat} {dn : NIdx → Option ConLeche.Name}
    {m m' : Mem} {a : AState} {vis : Word} {fe : IFEnv} {M : ModeMaps} {eb : Word}
    (hS : CoreS dn m a vis fe M eb) (t b : Word) (rs : List Word)
    (hc : callW p n "mk_lam" [t, b] m = some (rs, m')) :
    CoreRef (internLamE (decE t) (decE b)) a decH dn m vis fe M eb rs m' := by
  obtain ⟨s', rfl, -, hI⟩ := triple_of_callW (mkLam_spec p (hp.get "der_b") (hp.get "lam_find")
    (hp.get "lam_push") (hp.get "intern_lam") (hp.get "mk_lam") n ⟨m, Locals.init []⟩ t b) hc
  obtain ⟨hok, hD, hres⟩ := mkLam_ok m a hS.arena t b _ _ hI
  have hf := mkLamW_frameA m _ t b _ hI
  have hrun := AM.run_of_ok _ _ hok
  have hS' : CoreS dn _ _ vis fe M eb := hS.arena_frame hD
    (Keeps.run (keepsW_internLamE _ _) hrun) hf
    (fun b hb => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (by decide)
    (fun b hb => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun x hx => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl <;> decide)
    (fun x hx => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl <;> decide)
  exact ⟨hok, ⟨M, hS', KeptAll.refl _ _, StackKept.of_frame hf⟩, by
    rw [show internLamE (decE t) (decE b) = internE (.lam (decE t) (decE b)) from rfl, hres]; rfl,
    L.Ind.mkLamW_hw m a hS.arena t b _ _ hI⟩

/-! ## `iota_rec_spine` -/

/-- `whnf_app_iota` through its run at fuel `k + 1`, both outcomes, on a slice `(vo, vn)` holding
`va` below the top. -/
theorem appIota_at (p : Prog) (hq : StuckProg p) (hc : StuckCallees p) (k : Nat) (hk : KnotUpTo p k)
    (F : Nat) (hF : k ≤ F) (hn : k ≤ 2 ^ 62) (m : Mem) (a₀ : AState)
    (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv) (M : ModeMaps) (eb mode d hd vo vn : Word)
    (va : Array EIdx) (hs : SlotPre ⟨m, Locals.init []⟩ a₀ dn vis fe M eb mode) (hhd : HW hd)
    (hva : SpineR m vo vn va) (hlo : vo.toNat + vn.toNat ≤ (spTop m).toNat) :
    CoreSpec p (k + 1) "whnf_app_iota" [mode, vis, d, hd, vo, vn]
      (whnfAppIota (decMode mode) (coreKnot (decMode mode) (decEager mode) fe id F) fe d.toNat
        (decE hd) va va.size) decOptR ⟨m, Locals.init []⟩ a₀ dn vis fe M eb ResW ∧
    (RecEtaG p (k + 1) → CoreSpecE p (k + 1) "whnf_app_iota" [mode, vis, d, hd, vo, vn]
      (whnfAppIota (decMode mode) (coreKnot (decMode mode) (decEager mode) fe id F) fe d.toNat
        (decE hd) va va.size) ⟨m, Locals.init []⟩ a₀) :=
  ⟨RefE.coreSpec (whnfAppIotaE_spec p hq.leaf.core.appIota (k + 1) ⟨m, Locals.init []⟩ mode vis d hd vo vn)
      (appIota_ref p hq.leaf.core hc.coreC k hk F hF hn _ a₀ dn vis fe M eb mode d hd vo vn va hs hhd
        hva hlo),
    fun hG => RefE.coreSpecE (whnfAppIotaE_spec p hq.leaf.core.appIota (k + 1) ⟨m, Locals.init []⟩ mode
      vis d hd vo vn) hG.nv (hG.app.mono (Nat.le_succ k))
      (appIota_ref p hq.leaf.core hc.coreC k hk F hF hn _ a₀ dn vis fe M eb mode d hd vo vn va hs hhd
        hva hlo)⟩

/-- **`iota_rec_spine` refines `iotaRecSpine`, both outcomes** (the stack top put back): the head
and the spine (`head_and_args`; a head that is no application with the empty slice), then
`whnf_app_iota` through its run; the errors are `iota_rec_at`'s. -/
@[refines ConRon.Arena.iotaRecSpine]
theorem irs_ref (p : Prog) (hq : StuckProg p) (hc : StuckCallees p) (n : Nat) (hk : KnotUpTo p n)
    (F : Nat) (hF : n ≤ F) (hn : n ≤ 2 ^ 62) (s₀ : St) (a₀ : AState)
    (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv) (M : ModeMaps) (eb mode d e : Word)
    (hs : SlotPre s₀ a₀ dn vis fe M eb mode) (he : HW e) :
    RefE (RecEtaG p n) (irsE p (n + 1) s₀.mem mode vis d e)
      (iotaRecSpine (decMode mode) (coreKnot (decMode mode) (decEager mode) fe id F) fe d.toNat (decE e))
      a₀ (CorePost decOptR dn s₀.mem vis fe M eb ResW) := by
  have hS := hs.rel
  simp only [irsE]
  unfold iotaRecSpine
  by_cases h4 : tagW e ≠ 4
  · rw [ite_eq_left h4]
    have hnapp : (decE e).tag ≠ ETag.app := fun h => h4 ((decE_tag_app (e := e) he).mp h)
    have hha : (headAndArgs (decE e)).run a₀ = .ok ((decE e, #[]), a₀) := by
      simp [headAndArgs, hnapp]; rfl
    refine RefE.bind_right hha ?_
    simp only
    cases n with
    | zero => exact RefE.callE_zero (fun _ => rfl)
    | succ k =>
    have hsp0 : SpineR s₀.mem 0 0 #[] := ⟨rfl, by simp, fun i hi => absurd hi (by simp),
      fun i h => absurd h (by simp)⟩
    have hA := appIota_at p hq hc k (hk.mono (by omega)) F (by omega) (by omega) s₀.mem a₀ dn vis fe M eb
      mode d e 0 0 #[] ⟨hS, hs.mode4, hs.eb_mode⟩ he hsp0 (by simp)
    rw [← bind_pure (whnfAppIota _ _ _ _ _ _ _)]
    refine RefE.bind_callE (s₀ := ⟨s₀.mem, Locals.init []⟩) (fun _ => rfl) hA.1 (fun hG => hA.2 hG)
      fun r₂ m₂ _ h₂ => RefE.ret rfl ⟨h₂.after, ?_, by simpa [ResW] using h₂.resOk⟩
    simp only [decOptR, List.headD_cons, List.tail_cons]
  rw [ite_eq_right h4]
  have h4' : tagW e = 4 := by simpa using h4
  refine RefE.bindLift (fun _ => rfl) fun r₁ m₁ hc1 => ?_
  obtain ⟨t₁, ht₁, -, hf₁, hg₁, hhw, ho1, htop1, xs, hha, hxs⟩ := triple_of_callW
    (headAndArgs_app p hq.leaf.core.spine n s₀ a₀ hS.arena.base e he h4' hS.spn) hc1
  rw [ht₁] at hf₁ hg₁ htop1 hxs
  refine ⟨_, _, hha, ?_⟩
  have hS₁ := hS.frame_stk hf₁ (by simp) (by simp)
  have hb1 := hxs.bound
  have hspn₁ := hS₁.spn
  have hadd : (r₁.tail.headD 0 + r₁.tail.tail.headD 0).toNat =
      (r₁.tail.headD 0).toNat + (r₁.tail.tail.headD 0).toNat := L.toNat_add_of_lt _ _ (by omega)
  have hlo : (r₁.tail.headD 0).toNat + (r₁.tail.tail.headD 0).toNat ≤ (spTop m₁).toNat := by
    rw [htop1, ← ho1, hadd]; exact Nat.le_refl _
  have hs₁ : SlotPre ⟨m₁, Locals.init []⟩ a₀ dn vis fe M eb mode := ⟨hS₁, hs.mode4, hs.eb_mode⟩
  simp only [irsE.k_head_and_args]
  cases n with
  | zero => exact RefE.callE_zero (fun _ => rfl)
  | succ k =>
  have hA := appIota_at p hq hc k (hk.mono (by omega)) F (by omega) (by omega) m₁ a₀ dn vis fe M eb
    mode d _ _ _ xs hs₁ hhw hxs hlo
  rw [← bind_pure (whnfAppIota _ _ _ _ _ _ _)]
  refine RefE.bind_callE (s₀ := ⟨m₁, Locals.init []⟩) (fun _ => rfl) hA.1 (fun hG => hA.2 hG)
    fun r₂ m₂ _ h₂ => ?_
  obtain ⟨-, ⟨M₂, hS₂, hK₂, hSt₂⟩, hres2, hrw2⟩ := h₂
  refine RefE.ret rfl ⟨⟨M₂, hS₂.frame_stk (MemFrame.setCtl m₂ 136 _) (by simp) (by simp), hK₂,
    StackKept.restoreG' (hg₁.trans hSt₂.toGrew)⟩, ?_, ?_⟩
  · simp only [decOptR, List.headD_cons, List.tail_cons]
  · simpa [ResW] using hrw2

/-! ## `rec_eta_tele` -/

/-- `rec_eta_tele` at `k = 0`: the full application ι-reduced, at the verified mode its type
checked against `T`. -/
theorem ret_zero (p : Prog) (hq : StuckProg p) (hc : StuckCallees p) (n : Nat) (hk : KnotUpTo p n)
    (F : Nat) (hF : n ≤ F) (hn : n ≤ 2 ^ 62) (s₀ : St) (a₀ : AState)
    (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv) (M : ModeMaps) (eb mode d f T : Word)
    (hs : SlotPre s₀ a₀ dn vis fe M eb mode) (hf : HW f) (hT : HW T) :
    RefE (RecEtaG p n) (retE.k_iota_rec_spine p n mode vis d T (irsE p n s₀.mem mode vis d f))
      (recEtaTele (decMode mode) (coreKnot (decMode mode) (decEager mode) fe id F) fe 0 d.toNat (decE f)
        (decE T)) a₀ (CorePost decOptR dn s₀.mem vis fe M eb ResW) := by
  have hK := hk n (Nat.le_refl _)
  simp only [recEtaTele]
  cases n with
  | zero => simp only [irsE]; exact RefE.of_cls0 (e := .outOfFuel) rfl
  | succ N =>
  refine RefE.bind_coreE (w := id) (fun _ => rfl) (fun hG => hG.mono (Nat.le_succ N))
    (irs_ref p hq hc N (hk.mono (Nat.le_succ N)) F (by omega) (by omega) s₀ a₀ dn vis fe M eb mode d f
      hs hf)
    (fun r₁ m₁ _ h₁ M₁ hS₁ _ => ?_)
  have hs₁ : SlotPre ⟨m₁, Locals.init []⟩ _ dn vis fe M₁ eb mode := ⟨hS₁, hs.mode4, hs.eb_mode⟩
  by_cases h0 : r₁.headD 0 = 0
  · rw [retE.k_iota_rec_spine.arm1 _ _ _ _ _ _ _ _ h0]
    have : decOptR r₁ = none := by rw [decOptR, h0]; rfl
    rw [this]
    exact RefE.ret rfl (CorePost.ret hS₁ rfl ⟨hw0, hw0⟩)
  have : decOptR r₁ = some (decE (r₁.tail.headD 0)) := decOpt_ne _ _ h0
  rw [this]
  simp only
  have hr1 : HW (r₁.tail.headD 0) := h₁.resOk.2
  rw [L.Arena.decMode_verified mode hs.mode4]
  by_cases hm : mode &&& 1 = 0
  · rw [retE.k_iota_rec_spine.arm2 _ _ _ _ _ _ _ _ h0 hm]
    simp only [hm, decide_true, ↓reduceIte]
    refine RefE.bind_callE (fun _ => rfl) (hK.infer F _ _ dn vis fe M₁ eb mode d _ hF hn hs₁ hr1)
      (fun (hG : RecEtaG p (N + 1)) => (hG.knot (N + 1) (Nat.le_refl _)).infer F _ _ dn vis fe M₁ eb mode d _
        hF hn hs₁ hr1)
      fun r₂ m₂ _ h₂ => RefE.after_core (w := id) h₂ fun M₂ hS₂ _ => ?_
    have hs₂ : SlotPre ⟨m₂, Locals.init []⟩ _ dn vis fe M₂ eb mode := ⟨hS₂, hs.mode4, hs.eb_mode⟩
    simp only [retE.k_infer]
    refine RefE.bind_callE (fun _ => rfl) (hK.defeq F _ _ dn vis fe M₂ eb mode d _ _ hF hn hs₂ h₂.resOk hT)
      (fun (hG : RecEtaG p (N + 1)) => (hG.knot (N + 1) (Nat.le_refl _)).defeq F _ _ dn vis fe M₂ eb mode d _ _
        hF hn hs₂ h₂.resOk hT)
      fun r₃ m₃ _ h₃ => RefE.after_core (w := id) h₃ fun M₃ hS₃ _ => ?_
    simp only [retE.k_defeq]
    by_cases g0 : r₃.headD 0 = 0
    · rw [ite_eq_left g0, L.Arena.decBool_false_of g0]
      exact RefE.ret rfl (CorePost.ret hS₃ rfl ⟨hw0, hw0⟩)
    rw [ite_eq_right g0, L.Arena.decBool_true_of g0]
    simp only [↓reduceIte, retE.j1]
    exact RefE.ret rfl (CorePost.ret hS₃ (by simp [decOptR, decOpt]) ⟨hw1, hr1⟩)
  rw [retE.k_iota_rec_spine.arm3 _ _ _ _ _ _ _ _ h0 hm]
  simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, retE.j1]
  exact RefE.ret rfl (CorePost.ret hS₁ (by simp [decOptR, decOpt]) ⟨hw1, hr1⟩)

/-- `rec_eta_tele` past `k ≠ 0`, given the recursive call's refinement. -/
theorem ret_step (p : Prog) (hq : StuckProg p) (hc : StuckCallees p) (n : Nat) (hk : KnotUpTo p n)
    (F : Nat) (hF : n ≤ F) (hn : n ≤ 2 ^ 62) (s₀ : St) (a₀ : AState)
    (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv) (M : ModeMaps) (eb mode k d f T : Word)
    (hs : SlotPre s₀ a₀ dn vis fe M eb mode) (_hf : HW f) (hT : HW T) (hk0 : k ≠ 0)
    (hrec : ∀ (s₁ : St) (a₁ : AState) (M₁ : ModeMaps) (f2 t2 : Word),
      SlotPre s₁ a₁ dn vis fe M₁ eb mode → HW f2 → HW t2 → d + 1 ≠ 0 →
      RefE (RecEtaG p n) (retE p n s₁.mem mode vis (k - 1) (d + 1) f2 t2)
        (recEtaTele (decMode mode) (coreKnot (decMode mode) (decEager mode) fe id F) fe (k - 1).toNat
          (d + 1).toNat (decE f2) (decE t2)) a₁ (CorePost decOptR dn s₁.mem vis fe M₁ eb ResW)) :
    RefE (RecEtaG p n) (retE p (n + 1) s₀.mem mode vis k d f T)
      (recEtaTele (decMode mode) (coreKnot (decMode mode) (decEager mode) fe id F) fe k.toNat d.toNat
        (decE f) (decE T)) a₀ (CorePost decOptR dn s₀.mem vis fe M eb ResW) := by
  have hS := hs.rel
  have hK := hk n (Nat.le_refl _)
  have hkk : k.toNat = (k - 1).toNat + 1 := by
    have : k.toNat ≠ 0 := fun e => hk0 (UInt64.toNat_inj.mp (by simpa using e))
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]; simp; omega
  rw [retE.eq_2, ite_eq_right hk0, hkk]
  simp only [recEtaTele]
  refine RefE.bind_callE (fun _ => retE.k_whnf.none ..) (hK.whnf F _ _ dn vis fe M eb mode d T hF hn hs hT)
    (fun (hG : RecEtaG p n) => (hG.knot n (Nat.le_refl _)).whnf F _ _ dn vis fe M eb mode d T hF hn hs hT)
    fun r₁ m₁ _ h₁ => RefE.after_core (w := id) h₁ fun M₁ hS₁ _ => ?_
  have hw1' : HW (r₁.headD 0) := h₁.resOk
  simp only [decH, decE_tag_forallE_beq _ hw1']
  by_cases h6 : tagW (r₁.headD 0) ≠ 6
  · rw [retE.k_whnf.arm1 _ _ _ _ _ _ _ _ _ h6]
    simp only [h6, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact RefE.ret rfl (CorePost.ret hS₁ rfl ⟨hw0, hw0⟩)
  have h6' : tagW (r₁.headD 0) = 6 := by simpa using h6
  simp only [h6', decide_true, ↓reduceIte]
  by_cases hd : d + 1 = 0
  · rw [retE.k_whnf.abort1 _ _ _ _ _ _ _ _ _ h6' hd]; exact RefE.of_cls0 rfl
  by_cases ht : tierW (r₁.headD 0) ≠ 0 ∧ rdW (m₁.arr64 CTL) 1 = 0
  · rw [retE.k_whnf.abort2 _ _ _ _ _ _ _ _ _ h6' hd ht]; exact RefE.of_cls0 rfl
  by_cases hi : tcnt m₁ FORALL (tierW (r₁.headD 0)) ≤ idxW (r₁.headD 0)
  · rw [retE.k_whnf.abort3 _ _ _ _ _ _ _ _ _ h6' hd ht hi]; exact RefE.of_cls0 rfl
  rw [retE.k_whnf.arm2 _ _ _ _ _ _ _ _ _ h6' hd ht hi]
  have hvo : viewOK m₁ (r₁.headD 0) FORALL := ⟨ht, by simpa using hi⟩
  obtain ⟨-, hdom, hbody⟩ := view_forall m₁ _ hS₁.arena.base (r₁.headD 0) hw1' hvo h6'
  refine RefE.bind_right (by rw [L.Arena.viewBind_run,
    viewBind_forall m₁ _ hS₁.arena.base (r₁.headD 0) hw1' hvo h6']) ?_
  simp only
  refine RefE.bind_callW (fun _ => retE.k_intern_fvar.none ..)
    (internFVar_coreSpec hq.body n ⟨m₁, Locals.init []⟩ hS₁ d _ hdom)
    fun r₂ m₂ _ h₂ => RefE.after_core (w := id) h₂ fun M₂ hS₂ _ => ?_
  rw [retE.k_intern_fvar.eq_2]
  refine RefE.bind_callW (fun _ => retE.k_inst1.none ..)
    (hc.inst1 n ⟨m₂, Locals.init []⟩ _ dn vis fe M₂ eb _ (r₂.headD 0) 0 hS₂ hbody h₂.resOk)
    fun r₃ m₃ _ h₃ => RefE.after_core (w := id) h₃ fun M₃ hS₃ _ => ?_
  rw [retE.k_inst1.eq_2]
  refine RefE.onlySim (fun _ => retE.k_mk_app.none ..)
    (fun _ _ h => mkApp_core hq.leaf.core.spine hS₃ f (r₂.headD 0) _ h)
    fun r₄ m₄ h₄ => RefE.bind_core (w := id) h₄ fun M₄ hS₄ _ => ?_
  rw [retE.k_mk_app.arm1, ← L.toNat_add_one_of_ne _ hd]
  refine RefE.bind_coreE (w := id) (fun _ => rfl) id
    (hrec ⟨m₄, Locals.init []⟩ _ M₄ _ _ ⟨hS₄, hs.mode4, hs.eb_mode⟩ h₄.resOk h₃.resOk hd)
    (fun r₅ m₅ _ h₅ M₅ hS₅ _ => ?_)
  by_cases g0 : r₅.headD 0 = 0
  · rw [retE.k_rec_eta_tele.arm1 _ _ _ _ _ _ g0]
    have : decOptR r₅ = none := by rw [decOptR, g0]; rfl
    rw [this]
    exact RefE.ret rfl (CorePost.ret hS₅ rfl ⟨hw0, hw0⟩)
  rw [retE.k_rec_eta_tele.arm2 _ _ _ _ _ _ g0]
  have : decOptR r₅ = some (decE (r₅.tail.headD 0)) := decOpt_ne _ _ g0
  rw [this]
  simp only
  refine RefE.bind_callW (fun _ => retE.k_abs_entry.none ..)
    (hc.defeq.abstract1 n ⟨m₅, Locals.init []⟩ _ dn vis fe M₅ eb _ d 0 hS₅ h₅.resOk.2)
    fun r₆ m₆ _ h₆ => RefE.after_core (w := id) h₆ fun M₆ hS₆ _ => ?_
  rw [retE.k_abs_entry.arm1]
  refine RefE.onlySim (fun _ => retE.k_mk_lam.none ..)
    (fun _ _ h => mkLam_core hq.abs hS₆ _ (r₆.headD 0) _ h)
    fun r₇ m₇ h₇ => RefE.bind_core (w := id) h₇ fun M₇ hS₇ _ => ?_
  rw [retE.k_mk_lam.arm1]
  exact RefE.ret rfl (CorePost.ret hS₇ (by simp [decOptR, decOpt, decH]) ⟨hw1, h₇.resOk⟩)

/-- **`rec_eta_tele` refines `recEtaTele`, both outcomes** (`k` binders to open, `f` of type
`T`): the errors are the knot's slots' and `iota_rec_at`'s. -/
theorem ret_ref (p : Prog) (hq : StuckProg p) (hc : StuckCallees p) :
    ∀ (n : Nat), KnotUpTo p n → ∀ (F : Nat) (s₀ : St) (a₀ : AState)
    (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv) (M : ModeMaps)
    (eb mode k d f T : Word), n ≤ F → n ≤ 2 ^ 62 →
    SlotPre s₀ a₀ dn vis fe M eb mode → HW f → HW T →
    RefE (RecEtaG p n) (retE p (n + 1) s₀.mem mode vis k d f T)
      (recEtaTele (decMode mode) (coreKnot (decMode mode) (decEager mode) fe id F) fe k.toNat d.toNat
        (decE f) (decE T)) a₀ (CorePost decOptR dn s₀.mem vis fe M eb ResW) := by
  intro n
  induction n with
  | zero =>
    intro hk F s₀ a₀ dn vis fe M eb mode k d f T hF hn hs hf hT
    by_cases hk0 : k = 0
    · rw [retE.eq_2, ite_eq_left hk0, show k.toNat = 0 by simp [hk0]]
      exact ret_zero p hq hc 0 hk F hF hn s₀ a₀ dn vis fe M eb mode d f T hs hf hT
    exact ret_step p hq hc 0 hk F hF hn s₀ a₀ dn vis fe M eb mode k d f T hs hf hT hk0
      fun _ _ _ _ _ _ _ _ _ => by rw [retE.eq_1]; exact RefE.of_cls0 (e := .outOfFuel) rfl
  | succ N ih =>
    intro hk F s₀ a₀ dn vis fe M eb mode k d f T hF hn hs hf hT
    by_cases hk0 : k = 0
    · rw [retE.eq_2, ite_eq_left hk0, show k.toNat = 0 by simp [hk0]]
      exact ret_zero p hq hc (N + 1) hk F hF hn s₀ a₀ dn vis fe M eb mode d f T hs hf hT
    exact ret_step p hq hc (N + 1) hk F hF hn s₀ a₀ dn vis fe M eb mode k d f T hs hf hT hk0
      fun s₁ a₁ M₁ f2 t2 hs₁ hf2 ht2 _ =>
        (ih (hk.mono (Nat.le_succ N)) F s₁ a₁ dn vis fe M₁ eb mode (k - 1) (d + 1) f2 t2 (by omega)
          (by omega) hs₁ hf2 ht2).monoG (fun hG => hG.mono (Nat.le_succ N))

/-! ## `rec_eta_cert` -/

/-- **`rec_eta_cert` refines `recEtaCert`, both outcomes**: `a` neutral, `b` a partially applied
recursor, its io-inferred type, the expansion, then the `defeq` slot. -/
theorem rec_ref (p : Prog) (hq : StuckProg p) (hc : StuckCallees p) (n : Nat) (hk : KnotUpTo p n)
    (F : Nat) (hF : n ≤ F) (hn : n ≤ 2 ^ 62) (s₀ : St) (a₀ : AState)
    (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv) (M : ModeMaps) (eb mode d a b : Word)
    (hs : SlotPre s₀ a₀ dn vis fe M eb mode) (ha : HW a) (hb : HW b) :
    RefE (RecEtaG p n) (recE p (n + 1) s₀.mem mode vis d a b)
      (recEtaCert (decMode mode) (coreKnot (decMode mode) (decEager mode) fe id F) fe d.toNat (decE a)
        (decE b)) a₀ (CorePost decBool dn s₀.mem vis fe M eb ResH) := by
  have hK := hk n (Nat.le_refl _)
  simp only [recE]
  unfold recEtaCert
  refine RefE.bind_callW (fun _ => rfl) (ioNeutral_at p hq.leaf n s₀ a₀ dn vis fe M eb a hs.rel ha)
    fun r₁ m₁ _ h₁ => RefE.after_core (w := id) h₁ fun M₁ hS₁ _ => ?_
  dsimp only [recE.k_io_neutral]
  by_cases h0 : r₁.headD 0 = 0
  · rw [ite_eq_left h0, L.Arena.decBool_false_of h0]
    exact RefE.ret rfl (CorePost.ret hS₁ rfl hw0)
  rw [ite_eq_right h0, L.Arena.decBool_true_of h0]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine RefE.bind_coreE (w := id) (fun _ => rfl) (fun _ => trivial)
    (rep_ref p hq (G := True) n m₁ _ hS₁ b hb) (fun r₂ m₂ _ h₂ M₂ hS₂ _ => ?_)
  dsimp only [recE.k_rec_eta_partial]
  by_cases g0 : r₂.headD 0 = 0
  · rw [ite_eq_left g0]
    have : decOptNat r₂ = none := by rw [decOptNat, ite_eq_left g0]
    rw [this]
    exact RefE.ret rfl (CorePost.ret hS₂ rfl hw0)
  rw [ite_eq_right g0]
  have : decOptNat r₂ = some (r₂.tail.headD 0).toNat := by rw [decOptNat, ite_eq_right g0]
  rw [this]
  simp only
  have hs₂ : SlotPre ⟨m₂, Locals.init []⟩ _ dn vis fe M₂ eb mode := ⟨hS₂, hs.mode4, hs.eb_mode⟩
  refine RefE.bind_callE (fun _ => rfl) (hK.inferIO F _ _ dn vis fe M₂ eb mode d b hF hn hs₂ hb)
    (fun (hG : RecEtaG p n) => (hG.knot n (Nat.le_refl _)).inferIO F _ _ dn vis fe M₂ eb mode d b hF hn hs₂
      hb)
    fun r₃ m₃ _ h₃ => RefE.after_core (w := id) h₃ fun M₃ hS₃ _ => ?_
  dsimp only [recE.k_infer_io]
  cases n with
  | zero => rw [retE.eq_1]; exact RefE.of_cls0 (e := .outOfFuel) rfl
  | succ N =>
  refine RefE.bind_coreE (w := id) (fun _ => rfl) (fun hG => hG.mono (Nat.le_succ N))
    (ret_ref p hq hc N (hk.mono (Nat.le_succ N)) F ⟨m₃, Locals.init []⟩ _ dn vis fe M₃ eb mode
      (r₂.tail.headD 0) d b (r₃.headD 0) (by omega) (by omega) ⟨hS₃, hs.mode4, hs.eb_mode⟩ hb h₃.resOk)
    (fun r₄ m₄ _ h₄ M₄ hS₄ _ => ?_)
  dsimp only [recE.k_rec_eta_tele]
  by_cases g4 : r₄.headD 0 = 0
  · rw [ite_eq_left g4]
    have : decOptR r₄ = none := by rw [decOptR, g4]; rfl
    rw [this]
    exact RefE.ret rfl (CorePost.ret hS₄ rfl hw0)
  rw [ite_eq_right g4]
  have : decOptR r₄ = some (decE (r₄.tail.headD 0)) := decOpt_ne _ _ g4
  rw [this]
  simp only
  have hs₄ : SlotPre ⟨m₄, Locals.init []⟩ _ dn vis fe M₄ eb mode := ⟨hS₄, hs.mode4, hs.eb_mode⟩
  rw [← bind_pure ((coreKnot (decMode mode) (decEager mode) fe id F).defeq _ _ _)]
  exact RefE.bind_callE (fun _ => rfl) (hK.defeq F _ _ dn vis fe M₄ eb mode d a _ hF hn hs₄ ha h₄.resOk.2)
    (fun (hG : RecEtaG p (N + 1)) => (hG.knot (N + 1) (Nat.le_refl _)).defeq F _ _ dn vis fe M₄ eb mode d a _
      hF hn hs₄ ha h₄.resOk.2)
    fun _ _ _ h => RefE.ret rfl ⟨h.after, rfl, h.resOk⟩

/-- **`rec_eta_cert` refines `recEtaCert`** at the knot (`rec_ref`'s ok half). -/
@[refines ConRon.Arena.recEtaCert]
theorem recEtaCert_refines (p : Prog) (hq : StuckProg p) (hc : StuckCallees p) (n : Nat)
    (hk : KnotUpTo p n) (F : Nat) (hF : n ≤ F) (hn : n ≤ 2 ^ 62) (s₀ : St) (a₀ : AState)
    (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv) (M : ModeMaps) (eb mode d a b : Word)
    (hs : SlotPre s₀ a₀ dn vis fe M eb mode) (ha : HW a) (hb : HW b) :
    CoreSpec p (n + 1) "rec_eta_cert" [mode, vis, d, a, b]
      (recEtaCert (decMode mode) (coreKnot (decMode mode) (decEager mode) fe id F) fe d.toNat (decE a)
        (decE b)) decBool s₀ a₀ dn vis fe M eb :=
  RefE.coreSpec (recE_spec p hq.toCertProg (n + 1) s₀ mode vis d a b)
    (rec_ref p hq hc n hk F hF hn s₀ a₀ dn vis fe M eb mode d a b hs ha hb)

end L.Arena
