module

public import ConAgua.Arena.WhnfIota
public import ConAgua.Arena.RecLayout.RuleDec
import ConAgua.Arena.WhnfCoreRefine
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import Std.Tactic.BVDecide.Normalize.BitVec
public import Std.Tactic.BVDecide.Normalize.Prop
import Std.WP.Tactic
public import ConAgua.Arena.WhnfCoreProj
public import ConAgua.L.Examples
public import ConAgua.L.For
import ConAgua.Arena.DerRel
import ConAgua.Arena.SimLib
import ConAgua.Front.Preserve
import Std.WP.Triple.SpecLemmas
import all ConAgua.Arena.WhnfIota
import ConAgua.Arena.LdRd
import ConAgua.L.ModelGen
import ConAgua.L.WordOff
import ConAgua.Arena.IndView
import ConAgua.Arena.Inst1Refine
import ConAgua.Arena.RecLayout.CIDec

@[expose] public section

/-!
# ι-reduction: proofs of `WhnfIota.lean`'s specs (primed)

Each theorem here is the `WhnfIota.lean` statement of the same name, primed, with the program
hypotheses made explicit (the lane owner swaps them in).
-/

open ConRon.Arena
open Std.WP
open scoped Lean.Order

set_option experimental.vcgen true

namespace L.Arena

/-! ## Decoding rule records -/

theorem mapM_option_get {α β : Type} (f : α → Option β) : ∀ (l : List α) (rs : List β),
    l.mapM f = some rs → rs.length = l.length ∧ ∀ j (hj : j < l.length), f l[j] = rs[j]? := by
  intro l
  induction l with
  | nil => intro rs h; simp at h; subst h; simp
  | cons x l ih =>
    intro rs h
    simp only [List.mapM_cons, Option.pure_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, ys, hys, h⟩ := h
    cases h
    obtain ⟨h1, h2⟩ := ih ys hys
    refine ⟨by simp [h1], fun j hj => ?_⟩
    cases j with
    | zero => simp [hy]
    | succ j => simpa using h2 j (by simpa using hj)

/-! ## `find_rule(ro, rc, c)` -/

theorem uint64_succ_toNat (n i : Word) (h : i < n) : (i + 1).toNat = i.toNat + 1 :=
  L.toNat_add_one_of_word_lt _ _ h

/-- Model of the `find_rule` scan from index `i`, by the `Nat` index, over the word read `rd`
(L's tagged read `erRd m`; the L code aborts on a read past the array, so the spec only constrains
successful runs). -/
def frN (rd : Word → Word) (ro rc c : Word) (i : Nat) : List Word :=
  if i < rc.toNat then
    if rd (ro + Rule.size * UInt64.ofNat i) = c then [1, ro + Rule.size * UInt64.ofNat i] else frN rd ro rc c (i + 1)
  else [0, 0]
termination_by rc.toNat - i

theorem frN_end (rd : Word → Word) (ro rc c x : Word) (h : ¬ x < rc) : frN rd ro rc c x.toNat = [0, 0] := by
  rw [frN, ite_eq_right (fun e => h (UInt64.lt_iff_toNat_lt.mpr e))]
theorem frN_hit (rd : Word → Word) (ro rc c x : Word) (h : x < rc) (hc : rd (ro + Rule.size * x) = c) :
    frN rd ro rc c x.toNat = [1, ro + Rule.size * x] := by
  rw [frN, ite_eq_left (UInt64.lt_iff_toNat_lt.mp h)]; simp [hc]
theorem frN_miss (rd : Word → Word) (ro rc c x : Word) (h : x < rc) (hc : ¬ rd (ro + Rule.size * x) = c) :
    frN rd ro rc c x.toNat = frN rd ro rc c (x + 1).toNat := by
  rw [frN, ite_eq_left (UInt64.lt_iff_toNat_lt.mp h), L.toNat_add_one_of_word_lt _ _ h]; simp [hc]

theorem frN_hitT (m : Mem) (ro rc c x : Word) (h : x < rc)
    (hc : rdW (m.arr64 (tierA EREC ((ro + Rule.size * x) >>> 40))) ((ro + Rule.size * x) &&& 0xFFFFFFFFFF) = c) :
    frN (erRd m) ro rc c x.toNat = [1, ro + Rule.size * x] := frN_hit _ ro rc c x h hc
theorem frN_missT (m : Mem) (ro rc c x : Word) (h : x < rc)
    (hc : ¬ rdW (m.arr64 (tierA EREC ((ro + Rule.size * x) >>> 40))) ((ro + Rule.size * x) &&& 0xFFFFFFFFFF) = c) :
    frN (erRd m) ro rc c x.toNat = frN (erRd m) ro rc c (x + 1).toNat := frN_miss _ ro rc c x h hc

theorem findRuleLoop_spec (p : Prog) (k : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ True⦄ exec p k findRuleLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      frN (erRd s₀.mem) (s₀.loc 0) (s₀.loc 1) (s₀.loc 2) (s₀.loc 3).toNat = r.retOr [0, 0]; ⊤⦄ :=
  Triple.forUp_pre rfl (fun s => s.mem = s₀.mem ∧ s.loc 0 = s₀.loc 0 ∧ s.loc 1 = s₀.loc 1 ∧
      s.loc 2 = s₀.loc 2 ∧ frN (erRd s₀.mem) (s₀.loc 0) (s₀.loc 1) (s₀.loc 2) (s.loc 3).toNat =
        frN (erRd s₀.mem) (s₀.loc 0) (s₀.loc 1) (s₀.loc 2) (s₀.loc 3).toNat)
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (by grind [frN_end, Sig.retOr]) (fun k s₁ => by
      sym only [lang_grind, arena_grind] =>
        vcgen [evalE_tagE, evalE_idxAE, evalE_idxGE, step, evalE, evalC, evalArgs, setLoc, ld64,
          ld64_rdT_spec, evalE_tld, tld] <;> finish [frN_hitT, frN_missT, LoopPost]) k

theorem findRule_spec (p : Prog) (hp : p.lookup "find_rule" = some findRuleL) (k : Nat)
    (s₀ : St) (ro rc c : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p k) "find_rule" [ro, rc, c]
    ⦃fun r s' => LocEq s' s₀ ∧ s'.mem = s₀.mem ∧ frN (erRd s₀.mem) ro rc c 0 = r; ⊤⦄ := by
  rw [invoke_eq _ hp]
  simp only [callFn, findRuleL]
  cases k with
  | zero => vcgen [exec] <;> grind
  | succ k =>
    sym only [lang_grind, arena_grind] =>
      vcgen [evalE_tagE, evalE_idxAE, evalE_idxGE, exec, step, evalE, evalC, evalArgs, setLoc, setLocs,
        fun s₀ => Triple.step_exec (findRuleLoop_spec p (k + 1) s₀)] <;> finish

/-- Rule `i` of a decoded slice, as the model reads it. -/
theorem frN_at {R : Nat → Option Word} {rd : Word → Word} (hR : RdOK R rd) (ro rc : Word)
    (rules : List IRecRule)
    (hget : ∀ j, j < rc.toNat → decRule R (ro.toNat + Rule.size.toNat * j) = rules[j]?) (i : Nat) (hi : i < rc.toNat)
    (hlen : rules.length = rc.toNat) :
    ∃ rl w, rules.drop i = rl :: rules.drop (i + 1) ∧ rd (ro + Rule.size * UInt64.ofNat i) = w ∧
      HW w ∧ rl.ctor = decI w ∧ decRule R (ro + Rule.size * UInt64.ofNat i).toNat = some rl := by
  have hi' : (UInt64.ofNat i).toNat = i := by have := rc.toNat_lt; simp; omega
  obtain ⟨rl, hrl⟩ : ∃ rl, rules[i]? = some rl := ⟨rules[i], List.getElem?_eq_getElem (by omega)⟩
  have hdr := hget i hi
  rw [hrl] at hdr
  have hw := rule_idx hR ro (UInt64.ofNat i) (by rw [hi']; exact hdr)
  rw [hi'] at hw
  obtain ⟨w, hwE, hw32, hctor⟩ := decRule_ctorR hdr
  refine ⟨rl, w, ?_, hR.rd _ _ (by rw [hw]; exact hwE), hw32, hctor, by rw [hw]; exact hdr⟩
  rw [List.drop_eq_getElem_cons (by omega)]; simp [List.getElem?_eq_some_iff.mp hrl |>.2]

/-- **The scan model computes `findRule`**, by the model's own induction. -/
theorem frN_rel {R : Nat → Option Word} {rd : Word → Word} (hR : RdOK R rd) (ro rc c : Word)
    (hc : HW c) (rules : List IRecRule) (hlen : rules.length = rc.toNat)
    (hget : ∀ j, j < rc.toNat → decRule R (ro.toNat + Rule.size.toNat * j) = rules[j]?) (i : Nat) :
    findRule (rules.drop i) (decI c) =
      (if (frN rd ro rc c i).headD 0 = 0 then none else decRule R ((frN rd ro rc c i).tail.headD 0).toNat) := by
  fun_induction frN rd ro rc c i with
  | case3 i hi => simp [List.drop_eq_nil_of_le (show rules.length ≤ i by omega), findRule]
  | case1 i hi hEq =>
    obtain ⟨rl, w, hdrop, hr, -, hctor, hdr⟩ := frN_at hR ro rc rules hget i hi hlen
    rw [hr] at hEq; subst hEq; simp [hdrop, findRule, hctor] at hdr ⊢; exact hdr.symm
  | case2 i hi hEq ih =>
    obtain ⟨rl, w, hdrop, hr, hw32, hctor, -⟩ := frN_at hR ro rc rules hget i hi hlen
    rw [hr] at hEq
    have hbeq : (rl.ctor == decI c) = false := by rw [hctor, decI_beq _ _ hw32 hc]; simpa using hEq
    rw [hdrop, findRule, hbeq]; simpa using ih

/-- **`find_rule` refines `findRule`.** `HW c` (`decI` truncates) is added to the statement; the
rules are decoded at both record tiers (`erecP`), read by L's tagged read. -/
@[refines ConRon.Arena.findRule]
theorem findRule_refines (p : Prog) (hp : p.lookup "find_rule" = some findRuleL) (n : Nat)
    (s₀ : St) (ro rc c : Word) (rules : List IRecRule) (hc : HW c)
    (hr : decRules (erecP s₀.mem) ro.toNat rc.toNat = some rules) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "find_rule" [ro, rc, c]
    ⦃fun r s' => s'.mem = s₀.mem ∧ LocEq s' s₀ ∧
      findRule rules (decI c) = decRuleAt s₀.mem (r.headD 0) (r.tail.headD 0); ⊤⦄ := by
  apply L.M.triple_of_run
  intro s r s' hs0 hrun
  obtain ⟨hloc, hmem, hW⟩ := L.M.of_run (P := fun s => s = s₀) hs0 hrun (findRule_spec p hp n s₀ ro rc c)
  obtain ⟨hl, hg⟩ := decRules_get hr
  have := frN_rel (erRdOK s₀.mem) ro rc c hc rules hl hg 0
  refine ⟨hmem, hloc, ?_⟩
  simpa [decRuleAt, hW] using this

/-! ## `rec_rule_k(ro, rc)` -/

/-! ## Pure reads -/

/-- **A run that reads only**: the twin's run leaves the state as it was, and the L run the
memory. -/
theorem CoreRef.of_pure {α : Type} [Inhabited α] {T : AM α} {a₀ : AState} {dec : List Word → α}
    {dn : NIdx → Option ConLeche.Name} {m₀ m : Mem} {vis : Word} {fe : IFEnv} {M : ModeMaps}
    {eb : Word} {r : List Word} {ok : List Word → Prop} {v : α}
    (hS : CoreS dn m₀ a₀ vis fe M eb) (hrun : T.run a₀ = .ok (v, a₀)) (hm : m = m₀)
    (hv : v = dec r) (hr : ok r) : CoreRef T a₀ dec dn m₀ vis fe M eb r m ok := by
  obtain ⟨hok, hst, hres⟩ := AM.of_run_ok _ _ _ _ hrun
  subst hm
  exact ⟨hok, by rw [hst]; exact ⟨M, hS, KeptAll.refl _ _, StackKept.refl _⟩, by rw [hres, hv], hr⟩

/-- Fuel zero runs nothing. -/
theorem invoke_zero_run (p : Prog) (f : FnName) (args : List Word) (s : St) (r : List Word) (s' : St)
    (h : (invoke p (exec p 0) f args).run s = .ok (r, s')) : False := by
  simp only [invoke, lookupFn] at h
  cases hl : p.lookup f with
  | none =>
    simp [hl] at h
    have : StateT.run (throw (Err.noFun f) : M FunDecl) s = .error (.noFun f) := rfl
    rw [this] at h
    cases h
  | some fd =>
    simp [hl, callFn, exec] at h
    have : StateT.run (throw Err.outOfFuel : M Sig) { mem := s.mem, loc := Locals.init args } = .error .outOfFuel := rfl
    rw [this] at h
    cases h

/-- Fuel zero runs nothing, so every triple about a call holds. -/
theorem invoke_zero_triple {p : Prog} {f : FnName} {args : List Word} {P : St → Prop}
    {Q : List Word → St → Prop} : ⦃fun s => P s⦄ invoke p (exec p 0) f args ⦃fun r s => Q r s; ⊤⦄ :=
  L.M.triple_of_run fun _ _ _ _ h => (invoke_zero_run _ _ _ _ _ _ h).elim

/-- **A refinement spec applied to a run**, as the twin's run. -/
theorem CoreSpec.run {α : Type} [Inhabited α] {p : Prog} {n : Nat} {f : FnName}
    {args : List Word} {T : AM α} {dec : List Word → α} {s₀ : St} {a₀ : AState}
    {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv} {M : ModeMaps} {eb : Word}
    {ok : List Word → Prop} (h : CoreSpec p n f args T dec s₀ a₀ dn vis fe M eb ok)
    {r : List Word} {m' : Mem} (hc : callW p n f args s₀.mem = some (r, m')) :
    T.run a₀ = .ok (dec r, AM.st T a₀) ∧ CoreAfter dn s₀.mem m' (AM.st T a₀) vis fe M eb ∧ ok r :=
  let ⟨hok, hA, hres, hr⟩ := h.of_callW hc
  ⟨hres ▸ AM.run_of_ok _ _ hok, hA, hr⟩

theorem decH_of (w : Word) (r : List Word) (h : w = r.headD 0) : decE w = decH r := by
  rw [h]; rfl

theorem resH_of_m2c (w : Word) (r : List Word) (h : w = r.headD 0) (hw : HW w) : ResH r := by
  unfold ResH; rw [← h]; exact hw

theorem decBool_false_of {r : List Word} (h : r.headD 0 = 0) : decBool r = false := by
  unfold decBool; rw [h]; rfl

theorem decBool_true_of {r : List Word} (h : ¬ r.headD 0 = 0) : decBool r = true := by
  unfold decBool; exact bne_iff_ne.mpr h

/-! ## Literal views -/

theorem viewLit_ok (m : Mem) (a : AState) (hR : ArenaR m a) (h : Word) (hh : HW h)
    (hv : viewOK m h LIT) :
    ∃ l, a.store.viewLit (decE h) = some l ∧ RecRel m (tierW h) (idxW h) ⟨l⟩ := by
  obtain ⟨k, hk, hkr⟩ := node_of m a h litCS RecRel (·.lits) _ hR.lit.2 hv.2
  refine ⟨k.l, ?_, hkr⟩
  simp only [EStore.viewLit, EStore.persGetLit]
  rw [proj_tier m a hR h hh (fun t i => t.getLit i) hv.1]
  simp only [ETables.getLit, Tbl.node?, decE_idx h (narrow_of_cnt m h hR.lit.2 rfl hv.2)]
  rw [hk]; rfl

/-! ## The program hypotheses

`IotaProg` only lists this file's own functions; the proofs also need the callees' code. The
structure grows with the functions proved. -/

structure IotaProg' (p : Prog) : Prop extends IotaProg p where
  spine : SpineProg p
  envrow : p.lookup "env_row_get" = some envRowGetL
  envfind : p.lookup "env_find" = some envFindL
  baserow : p.lookup "base_row_get" = some baseRowGetL
  ctf : p.lookup "ct_find" = some (memoFindG ctSch)
  ctp : p.lookup "ct_put" = some (memoPutG ctSch)
  rrf : p.lookup "rr_find" = some (memoFindG rrSch)
  rrp : p.lookup "rr_put" = some (memoPutG rrSch)
  pinat : p.lookup "pin_at" = some pinAtL
  projf : p.lookup "proj_find" = some projFind
  projp : p.lookup "proj_push" = some projPush
  proji : p.lookup "intern_proj" = some internProj
  mkproj : p.lookup "mk_proj" = some mkProj

/-! ## `ctor_view(vis, e)` -/

/-- **`ctor_view`'s model** (generated), its callees through their runs. -/
l_model ctorView_spec (p : Prog) (hp : IotaProg' p)
  fns [hp.ctorView ↦ ctorViewW]
  specs [callW_spec p n "get_app_fn", callW_spec p n "env_find"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rd_spec, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  finish [tierW, idxW]

/-- The `viewConst` projection of a `const` handle past its view checks. -/
theorem viewConst_cv (m : Mem) (a : AState) (hR : ArenaR m a) (h : Word) (hh : HW h)
    (hv : viewOK m h CONST) :
    a.store.viewConst (decE h) = some (decI (tfld m CONST (tierW h) (idxW h) 0),
      decI (tfld m CONST (tierW h) (idxW h) 1)) := by
  obtain ⟨k, hk, hn, hu⟩ := node_of m a h constCS CeRecRel (·.consts) _ hR.const hv.2
  simp only [EStore.viewConst, EStore.persGetConst]
  rw [proj_tier m a hR h hh (fun t i => t.getConst i) hv.1]
  simp only [ETables.getConst, Tbl.node?, decE_idx h (narrow_of_cnt m h hR.const rfl hv.2)]
  rw [hk]
  simp [hn, hu, decI_word]

/-- **`ctor_view` refines `ctorView`**: the major's view (`decMV`, read in the entry memory). -/
@[refines ConRon.Arena.ctorView]
theorem ctorView_refines (p : Prog) (hp : IotaProg' p) :
    ∀ (n : Nat) (s₀ : St) (a₀ : AState) (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv)
    (MM : ModeMaps) (eb e : Word), CoreS dn s₀.mem a₀ vis fe MM eb → HW e →
    CoreSpec p (n + 1) "ctor_view" [vis, e] (ctorView fe (decE e)) (decMV s₀.mem) s₀ a₀ dn vis fe MM eb
      (MVOk s₀.mem) := by
  intro n s₀ a₀ dn vis fe MM eb e hS he
  refine triple_post (ctorView_spec p hp (n + 1) s₀ vis e) fun r s' ⟨hloc, hW⟩ => ⟨hloc, ?_⟩
  have hR := hS.arena.base
  rw [ctorViewW.arm1] at hW
  rcases hc : callW p n "get_app_fn" [e] s₀.mem with _ | ⟨r₁, m₁⟩ <;>
    simp only [hc, ctorViewW.k_get_app_fn.none, ctorViewW.k_get_app_fn.eq_2, reduceCtorEq] at hW
  obtain ⟨t₁, ht₁, hm₁, -, hh1, hga⟩ := triple_of_callW
    (getAppFn_refines' p hp.spine.fn n s₀ a₀ hR e he) hc
  rw [ht₁] at hm₁
  subst hm₁
  have hstuck : (ctorView fe (decE e)).run a₀ = .ok (.stuck (decE e), a₀) →
      CoreRef (ctorView fe (decE e)) a₀ (decMV s₀.mem) dn s₀.mem vis fe MM eb [0, e, 0, 0, 0] s₀.mem
        (MVOk s₀.mem) := fun hrun =>
    CoreRef.of_pure hS hrun rfl (by simp) ⟨rfl, he, by simp, by simp, fun h => absurd rfl h⟩
  by_cases h3 : tagW (r₁.headD 0) ≠ 3
  · simp only [h3, ↓reduceIte, ne_eq, not_false_eq_true, Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, hm⟩ := hW
    rw [← hm]
    apply hstuck
    have ht : ((decE (r₁.headD 0)).tag == ETag.const) = false := by
      rw [decE_tag_const_beq _ hh1]; simpa using h3
    simp only [ctorView, StateT.run_bind, hga, except_ok_bind, ht, Bool.false_eq_true, ↓reduceIte]; rfl
  have h3' : tagW (r₁.headD 0) = 3 := by simpa using h3
  rw [ite_eq_right h3] at hW
  obtain ⟨hv1, hW⟩ := of_ite_none hW
  obtain ⟨hv2, hW⟩ := of_ite_none hW
  have hvo : viewOK s₀.mem (r₁.headD 0) CONST := ⟨hv1, UInt64.not_le.mp hv2⟩
  obtain ⟨-, hn32, hu32⟩ := L.Ind.view_const_f s₀.mem a₀ hR (r₁.headD 0) hh1 hvo h3'
  have hvc := viewConst_cv s₀.mem a₀ hR (r₁.headD 0) hh1 hvo
  generalize tfld s₀.mem CONST (tierW (r₁.headD 0)) (idxW (r₁.headD 0)) 0 = cw at hvc hn32 hW
  generalize tfld s₀.mem CONST (tierW (r₁.headD 0)) (idxW (r₁.headD 0)) 1 = uw at hvc hu32 hW
  have ht : ((decE (r₁.headD 0)).tag == ETag.const) = true := by
    rw [decE_tag_const_beq _ hh1]; simpa using h3'
  have hpre : (ctorView fe (decE e)).run a₀ =
      (match fe.find? (decI cw) with
        | some (.ctorInfo cvj nP nF induct) => pure (.ctor (decE e) (decI cw) (decI uw) cvj nP nF induct)
        | _ => pure (.stuck (decE e)) : AM MajorView).run a₀ := by
    simp only [ctorView, StateT.run_bind, hga, except_ok_bind, ht, ↓reduceIte]
    rw [show (viewConst (decE (r₁.headD 0))).run a₀ = .ok (a₀.store.viewConst (decE (r₁.headD 0)), a₀) from rfl, hvc]
    rfl
  rcases hc2 : callW p n "env_find" [cw, vis] s₀.mem with _ | ⟨r₂, m₂⟩ <;>
    simp only [hc2, ctorViewW.k_env_find.none, ctorViewW.k_env_find.eq_2, reduceCtorEq] at hW
  obtain ⟨t₂, ht₂, hm₂, -, hfind, hdec⟩ := triple_of_callW
    (envFind_refines p hp.envrow hp.baserow hp.envfind n s₀ vis _ hS.env hn32) hc2
  rw [ht₂] at hm₂
  subst hm₂
  by_cases h0 : r₂.headD 0 = 0
  · rw [ite_eq_left h0] at hW
    obtain ⟨rfl, hm⟩ := Prod.mk.inj (Option.some.inj hW)
    rw [← hm]
    apply hstuck
    have hnone : fe.find? (decI cw) = none := by rw [hfind]; simp only [envFound, h0, ↓reduceIte]
    rw [hpre, hnone]; rfl
  rw [ite_eq_right h0] at hW
  obtain ⟨ci, hci⟩ := hdec h0
  have hfind' : fe.find? (decI cw) = some ci := by
    rw [hfind]; simp only [envFound, h0, ↓reduceIte]; exact hci
  have hctor := decCI_ctorR (erRdOK s₀.mem) hci
  by_cases h4 : erRd s₀.mem (r₂.tail.headD 0) = 4
  · have h4' : ¬ rdW (s₀.mem.arr64 (L.tierA EREC (r₂.tail.headD 0 >>> 40)))
        (r₂.tail.headD 0 &&& 1099511627775) ≠ 4 := by simpa [erRd] using h4
    rw [ite_eq_right h4'] at hW
    obtain ⟨rfl, hm⟩ := Prod.mk.inj (Option.some.inj hW)
    rw [← hm]
    obtain ⟨cv, hcv, -⟩ := hctor.1 h4
    subst hcv
    refine CoreRef.of_pure hS (by rw [hpre, hfind']; rfl) rfl ?_ ⟨rfl, he, hn32, hu32, fun _ => ⟨_, _, _, _, hci⟩⟩
    exact (decMV_ctor (by decide) hci).symm
  · have h4' : rdW (s₀.mem.arr64 (L.tierA EREC (r₂.tail.headD 0 >>> 40)))
        (r₂.tail.headD 0 &&& 1099511627775) ≠ 4 := by simpa [erRd] using h4
    rw [ite_eq_left h4'] at hW
    obtain ⟨rfl, hm⟩ := Prod.mk.inj (Option.some.inj hW)
    rw [← hm]
    apply hstuck
    rw [hpre, hfind']
    have := hctor.2 h4
    cases ci <;> first | rfl | exact absurd rfl (this _ _ _ _)

/-! ## The relation across a memo write (`ct`, `rr`, `cv`: the constant caches)

A `find; put` into one of the constant caches writes its array (`96 ≤ arr < 128`) and its count
word `CTL[cs + 1]`; every other relation is framed, the memo's own is `memoRV_set`. -/

theorem CoreS.setMemo {dn : NIdx → Option ConLeche.Name} {m m' : Mem} {a : AState} {vis : Word}
    {fe : IFEnv} {M : ModeMaps} {eb : Word} (S : MemoSch) (c : Caches)
    (hS : CoreS dn m a vis fe M eb) (hf : MemFrame [S.arr] [S.cs + 1] m m')
    (h1 : 96 ≤ S.arr) (h2 : S.arr < 128) (h3 : (96 : Nat) ≤ S.cs.toNat) (h4 : S.cs.toNat + 1 < 128)
    (hc : CoreRM m' c M eb) (hL : c.readLC = a.caches.readLC) (hLs : c.readLsC = a.caches.readLsC)
    (hN : c.readNC = a.caches.readNC := by rfl) :
    CoreS dn m' { a with caches := c } vis fe M eb ∧ StackKept m m' := by
  obtain ⟨ar, har⟩ : ∃ ar : Nat, ar = S.arr := ⟨_, rfl⟩
  have n1 : 96 ≤ ar := by rw [har]; exact h1
  have n2 : ar < 128 := by rw [har]; exact h2
  have aA : ∀ lo hi : Nat, hi ≤ 96 ∨ 128 ≤ lo → AvoidA lo hi [S.arr] := fun lo hi h b hb => by
    simp only [List.mem_singleton] at hb; subst hb; simp only; rw [← har]; omega
  have aC : ∀ lo hi : Nat, hi ≤ 96 ∨ 128 ≤ lo → AvoidC lo hi [S.cs + 1] := fun lo hi h x hx => by
    simp only [List.mem_singleton] at hx; subst hx
    have : (S.cs + 1).toNat = S.cs.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    omega
  have hspn : m'.arr64 SPN = m.arr64 SPN :=
    hf.arr SPN (fun h => by simp at h; simp only [SPN] at h; rw [← har] at h; rw [← h] at n2; exact absurd n2 (by decide)) (by decide)
  have h136 : rdW (m'.arr64 CTL) 136 = rdW (m.arr64 CTL) 136 :=
    hf.ctl 136 (fun h => by
      simp at h
      have : (S.cs + 1).toNat = S.cs.toNat + 1 := by
        rw [UInt64.toNat_add]; simp; omega
      have h' := congrArg UInt64.toNat h
      simp at h'; omega)
  refine ⟨⟨⟨?_, ?_⟩, hc, ?_, ?_, ?_, ?_, hS.nwf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (ArenaR.frame_ext [S.arr] [S.cs + 1] (fun b hb => by
      simp at hb; subst hb; refine ⟨rfl, ?_⟩; simp only; rw [← har]; omega)
      (fun x hx => by
        simp at hx; subst hx
        have : (S.cs + 1).toNat = S.cs.toNat + 1 := by
          rw [UInt64.toNat_add]; simp; omega
        omega) m m' hf a hS.arena.base).caches_irrel c
  · have := DerR.frameM [S.arr] [S.cs + 1] m m' hf (fun b hb => by simp at hb; subst hb; simp only; rw [← har]; omega) a hS.arena.der
    exact DerR.of_store _ _ _ this rfl
  · exact hS.pins.congr (hf.arr PINS (fun h => by simp at h; simp only [PINS] at h; rw [← har] at h; rw [← h] at n2; exact absurd n2 (by decide))
      (by decide))
  · exact hS.env.frame (fun b hb => not_mem_envArrs (by have := aA 129 149 (Or.inr (by omega)) b hb; omega))
      (fun x hx => not_mem_envCtl (by have := aC 129 176 (Or.inr (by omega)) x hx; omega)) hf
  · intro h l e; exact hS.readL h l (by simpa [hL] using e)
  · intro h l e; exact hS.readLs h l (by simpa [hLs] using e)
  · exact hf.size EREC ▸ hS.erec
  · exact hf.size SPN ▸ hS.spn
  · exact hS.memos.frame_hi hf
      (fun b hb => by simp at hb; subst hb; refine ⟨rfl, ?_⟩; simp only; rw [← har]; omega)
      (fun x hx => by
        simp at hx; subst hx
        have : (S.cs + 1).toNat = S.cs.toNat + 1 := by
          rw [UInt64.toNat_add]; simp; omega
        omega)
      (fun b hb => by simp at hb; subst hb; simp only; rw [← har]; omega)
      (fun x hx => by
        simp at hx; subst hx
        have : (S.cs + 1).toNat = S.cs.toNat + 1 := by
          rw [UInt64.toNat_add]; simp; omega
        omega)
      (fun h => by
        simp only [List.mem_singleton, TieredArray.t0_inj] at h; have h2' := h2; rw [← h] at h2'
        exact absurd h2' (by decide))
      (fun h => by
        simp at h; have h' := congrArg UInt64.toNat h
        have : (S.cs + 1).toNat = S.cs.toNat + 1 := by
          rw [UInt64.toNat_add]; simp; omega
        simp at h'; omega)
  · exact hf.size BSTK ▸ hS.bstk
  · exact (hS.den.frameE (hf.arr EREC (fun h => by
      simp only [List.mem_singleton, TieredArray.t0_inj] at h; have h2' := h2; rw [← h] at h2'
      exact absurd h2' (by decide))
      (by decide))).caches rfl rfl hN
  · have hcs : (S.cs + 1).toNat = S.cs.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    exact hS.mode.frame hf
      (fun h => by simp at h; have h' := congrArg UInt64.toNat h; simp at h'; omega)
      (fun h => by simp at h; have h' := congrArg UInt64.toNat h; simp at h'; omega)
  · have hcs : (S.cs + 1).toNat = S.cs.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; omega
    exact hS.iwF hf (fun h => by
        simp only [List.mem_singleton, TieredArray.t0_inj] at h; have h2' := h2; rw [← h] at h2'
        exact absurd h2' (by decide))
      (fun h => by simp only [List.mem_singleton] at h; exact tier1_ne_t0 _ _ h)
      (fun h => by simp at h; have h' := congrArg UInt64.toNat h; simp at h'; omega)
      (fun h => by simp at h; have h' := congrArg UInt64.toNat h; simp at h'; omega)
      (fun h => by simp at h; have h' := congrArg UInt64.toNat h; simp at h'; omega)
  · refine StackKept.of_frame_range hf (fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb; simp only; omega)
      (fun x hx => by
      simp at hx; subst hx
      have : (S.cs + 1).toNat = S.cs.toNat + 1 := by
        rw [UInt64.toNat_add]; simp; omega
      omega)
      (LvlFree.of_ge fun x hx => by
        simp at hx; subst hx
        have : (S.cs + 1).toNat = S.cs.toNat + 1 := by
          rw [UInt64.toNat_add]; simp; omega
        omega)
      (fun h => by simp only [List.mem_singleton, TieredArray.t0_inj] at h; have h1' := h1; rw [← h] at h1'; simp [PT0] at h1')

/-- **`constTyC`'s `find; put`**: the tier across it. -/
theorem CoreRM.setCt {m m' : Mem} {c : Caches} {M : ModeMaps} {eb : Word} (h : CoreRM m c M eb)
    (k1 k2 w : Word) (hk1 : HW k1) (hk2 : HW k2) (hw : HW w)
    (hs : msetG ctSch m k1 k2 w = some m') :
    CoreRM m' { c with constTyC := c.constTyC.insert ((decI k1 : NIdx), (decI k2 : LsIdx)) (decE w) } M eb := by
  have hf := msetG_frame ctSch (coreSch_wf _ _ (by decide) (by decide)) m m' k1 k2 w hs
  have wf := coreSch_wf
  have fr : ∀ (S : MemoSch), S.WF → S.arr ≠ CTM → S.cs ≠ 109 → S.arr ∉ [ctSch.arr] ∧ S.cs ∉ [ctSch.cs + 1] :=
    fun S _ h1 h2 => ⟨by simpa using h1, by simpa using h2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.eb1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.wc.frame (wf _ _ (by decide) (by decide)) vh_const (by decide) (by decide) hf
  · exact h.wk.frame (wf _ _ (by decide) (by decide)) vh_const (by decide) (by decide) hf
  · exact h.wh.frame (wf _ _ (by decide) (by decide)) vh_const (by decide) (by decide) hf
  · exact h.inf.frame (wf _ _ (by decide) (by decide)) vh_const (by decide) (by decide) hf
  · exact h.io.frame (wf _ _ (by decide) (by decide)) vh_const (by decide) (by decide) hf
  · exact h.de.frame (wf _ _ (by decide) (by decide)) vb_const (by decide) (by decide) hf
  · exact memoRV_set ctSch (coreSch_wf _ _ (by decide) (by decide)) pairKey VH
      (fun _ _ _ _ _ h => h) m c.constTyC h.ct k1 k2 w ⟨hk1, hk2⟩ (decE w) ⟨rfl, hw⟩ m' hs
  · exact memoRV_frame _ (wf _ _ (by decide) (by decide)) _ _ [ctSch.arr] [ctSch.cs + 1]
      (by decide) (by decide) m m' hf (vh_const m m') _ h.cv
  · exact memoRV_frame _ (wf _ _ (by decide) (by decide)) _ _ [ctSch.arr] [ctSch.cs + 1]
      (by decide) (by decide) m m' hf (vh_const m m') _ h.rr
  · exact memoRG_frame _ (wf _ _ (by decide) (by decide)) _ _ [ctSch.arr] [ctSch.cs + 1]
      (by decide) (by decide) m m' hf _ h.lq
  · exact memoRG_frame _ (wf _ _ (by decide) (by decide)) _ _ [ctSch.arr] [ctSch.cs + 1]
      (by decide) (by decide) m m' hf _ h.lsq
  · exact memoRV_frame _ (wf _ _ (by decide) (by decide)) _ _ [ctSch.arr] [ctSch.cs + 1]
      (by decide) (by decide) m m' hf (vh_const m m') _ h.cb

/-- **`ruleBodyC`'s `find; put`**. -/
theorem CoreRM.setRr {m m' : Mem} {c : Caches} {M : ModeMaps} {eb : Word} (h : CoreRM m c M eb)
    (k1 k2 w : Word) (hk : k1.toNat < 2 ^ 32) (hw : HW w)
    (hs : msetG rrSch m k1 k2 w = some m') :
    CoreRM m' { c with ruleBodyC := c.ruleBodyC.insert (rrKey.dk k1 k2) (decE w) } M eb := by
  have hf := msetG_frame rrSch (coreSch_wf _ _ (by decide) (by decide)) m m' k1 k2 w hs
  have wf := coreSch_wf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.eb1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.wc.frame (wf _ _ (by decide) (by decide)) vh_const (by decide) (by decide) hf
  · exact h.wk.frame (wf _ _ (by decide) (by decide)) vh_const (by decide) (by decide) hf
  · exact h.wh.frame (wf _ _ (by decide) (by decide)) vh_const (by decide) (by decide) hf
  · exact h.inf.frame (wf _ _ (by decide) (by decide)) vh_const (by decide) (by decide) hf
  · exact h.io.frame (wf _ _ (by decide) (by decide)) vh_const (by decide) (by decide) hf
  · exact h.de.frame (wf _ _ (by decide) (by decide)) vb_const (by decide) (by decide) hf
  · exact memoRV_frame _ (wf _ _ (by decide) (by decide)) _ _ [rrSch.arr] [rrSch.cs + 1]
      (by decide) (by decide) m m' hf (vh_const m m') _ h.ct
  · exact memoRV_frame _ (wf _ _ (by decide) (by decide)) _ _ [rrSch.arr] [rrSch.cs + 1]
      (by decide) (by decide) m m' hf (vh_const m m') _ h.cv
  · exact memoRV_set rrSch (coreSch_wf _ _ (by decide) (by decide)) rrKey VH
      (fun _ _ _ _ _ h => h) m c.ruleBodyC h.rr k1 k2 w hk (decE w) ⟨rfl, hw⟩ m' hs
  · exact memoRG_frame _ (wf _ _ (by decide) (by decide)) _ _ [rrSch.arr] [rrSch.cs + 1]
      (by decide) (by decide) m m' hf _ h.lq
  · exact memoRG_frame _ (wf _ _ (by decide) (by decide)) _ _ [rrSch.arr] [rrSch.cs + 1]
      (by decide) (by decide) m m' hf _ h.lsq
  · exact memoRV_frame _ (wf _ _ (by decide) (by decide)) _ _ [rrSch.arr] [rrSch.cs + 1]
      (by decide) (by decide) m m' hf (vh_const m m') _ h.cb

/-! ## `const_ty_at`, `rule_body_at`: a memo in front of `inst_lp` -/

/-- **`const_ty_at`'s model `ctaW`** (generated), `inst_lp` through its run. -/
l_model constTyAt_spec (p : Prog) (hp : IotaProg' p)
  fns [hp.constTyAt ↦ ctaW]
  specs [memoFindG_spec ctSch p _ hp.ctf n, memoPutG_spec ctSch p _ hp.ctp n, callW_spec p n "inst_lp"]
  grind [arena_grind] finish [mvG]

/-- **`lam_body`'s model `lbW`** (generated): its loop `lbW.loop1`. -/
l_model lamBody_spec (p : Prog) (hp : p.lookup "lam_body" = some lamBodyL)
  fns [hp ↦ lbW list]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rd_spec, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  finish [tierW, idxW]

/-- **The `lam_body` loop refines `lamBody`**, by induction on the count left (`k - i`): read-only. -/
theorem lbW_ok (m : Mem) (a : AState) (hR : ArenaR m a) :
    ∀ (K n : Nat) (k e i : Word) (r : List Word) (m' : Mem), k.toNat - i.toNat = K → HW e →
      lbW.loop1 n m k e i = some (r, m') →
      m' = m ∧ (lamBody K (decE e)).run a = .ok (decE (r.headD 0), a) ∧ HW (r.headD 0) := by
  intro K
  induction K with
  | zero =>
    intro n k e i r m' hK he h
    have hni : ¬ i < k := fun hl => by have : i.toNat < k.toNat := hl; omega
    cases n with
    | zero => simp [lbW.loop1] at h
    | succ n =>
      rw [lbW.loop1.arm3 n m k e i hni] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨rfl, rfl, he⟩
  | succ K ih =>
    intro n k e i r m' hK he h
    have hlt : i < k := by have : i.toNat < k.toNat := by omega
                           exact this
    cases n with
    | zero => simp [lbW.loop1] at h
    | succ n =>
    by_cases h5 : tagW e ≠ 5
    · rw [lbW.loop1.arm1 n m k e i hlt h5] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨rfl, ?_, he⟩
      simp only [lamBody, decE_tag_lam_beq e he, h5, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
    have h5' : tagW e = 5 := by simpa using h5
    by_cases hv1 : tierW e ≠ 0 ∧ rdW (m.arr64 CTL) 1 = 0
    · rw [lbW.loop1.abort1 n m k e i hlt h5' hv1] at h; cases h
    by_cases hv2 : tcnt m LAM (tierW e) ≤ idxW e
    · rw [lbW.loop1.abort2 n m k e i hlt h5' hv1 hv2] at h; cases h
    rw [lbW.loop1.arm2 n m k e i hlt h5' hv1 hv2] at h
    have hvb := viewBind_lam m a hR e he ⟨hv1, UInt64.not_le.mp hv2⟩ h5'
    have hb := (view_lam m a hR e he ⟨hv1, UInt64.not_le.mp hv2⟩ h5').2.2
    obtain ⟨hm, hrun, hw⟩ := ih n k _ (i + 1) r m' (by have := uint64_succ_toNat k i hlt; omega) hb h
    refine ⟨hm, ?_, hw⟩
    simp only [lamBody, decE_tag_lam_beq e he, h5', decide_true, ↓reduceIte, StateT.run_bind, viewBind_run,
      hvb, except_ok_bind]
    exact hrun

/-- **`lam_body` as a run**: the memory and the state unchanged. -/
theorem callW_lamBody (p : Prog) (hp : p.lookup "lam_body" = some lamBodyL) (n : Nat) (m : Mem) (a : AState) (hR : ArenaR m a)
    (k e : Word) (he : HW e) (r : List Word) (m' : Mem) (h : callW p n "lam_body" [k, e] m = some (r, m')) :
    m' = m ∧ (lamBody k.toNat (decE e)).run a = .ok (decE (r.headD 0), a) ∧ HW (r.headD 0) := by
  obtain ⟨t, ht, -, hW⟩ := triple_of_callW (lamBody_spec p hp n ⟨m, Locals.init []⟩ k e) h
  rw [ht] at hW
  cases n with
  | zero => simp [lbW] at hW
  | succ n =>
    simp only [lbW] at hW
    exact lbW_ok m a hR k.toNat (n + 1) k e 0 r m' (by simp) he hW

/-- **`lam_body` refines `lamBody`** (read-only). -/
@[refines ConRon.Arena.lamBody]
theorem lamBody_refines (p : Prog) (hp : IotaProg' p) (n : Nat) (s₀ : St) (a₀ : AState)
    (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv) (MM : ModeMaps) (eb k e : Word)
    (hS : CoreS dn s₀.mem a₀ vis fe MM eb) (he : HW e) :
    CoreSpec p (n + 1) "lam_body" [k, e] (lamBody k.toNat (decE e)) decH s₀ a₀ dn vis fe MM eb := by
  refine triple_post (lamBody_spec p hp.lamBody (n + 1) s₀ k e) fun r s' ⟨hloc, hW⟩ => ⟨hloc, ?_⟩
  simp only [lbW] at hW
  obtain ⟨hm, hrun, hw⟩ := lbW_ok s₀.mem a₀ hS.arena.base k.toNat (n + 1) k e 0 r s'.mem (by simp) he hW
  exact CoreRef.of_pure hS hrun hm rfl (by unfold ResH; exact hw)

/-- **`drop_args`'s model `daW`** (generated): its loop `daW.loop1`. -/
l_model dropArgs_spec (p : Prog) (hp : IotaProg' p)
  fns [hp.dropArgs ↦ daW list]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rd_spec, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  finish [tierW, idxW]

/-- **The `drop_args` loop refines `dropArgs`**, by induction on the count left (`k - i`):
read-only. -/
theorem daW_ok (m : Mem) (a : AState) (hR : ArenaR m a) :
    ∀ (K n : Nat) (k e i : Word) (r : List Word) (m' : Mem), k.toNat - i.toNat = K → HW e →
      daW.loop1 n m k e i = some (r, m') →
      m' = m ∧ (dropArgs K (decE e)).run a = .ok (decE (r.headD 0), a) ∧ HW (r.headD 0) := by
  intro K
  induction K with
  | zero =>
    intro n k e i r m' hK he h
    have hni : ¬ i < k := fun hl => by have : i.toNat < k.toNat := hl; omega
    cases n with
    | zero => simp [daW.loop1] at h
    | succ n =>
      rw [daW.loop1.arm3 n m k e i hni] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨rfl, rfl, he⟩
  | succ K ih =>
    intro n k e i r m' hK he h
    have hlt : i < k := by have : i.toNat < k.toNat := by omega
                           exact this
    cases n with
    | zero => simp [daW.loop1] at h
    | succ n =>
    by_cases h4 : tagW e ≠ 4
    · rw [daW.loop1.arm1 n m k e i hlt h4] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨rfl, ?_, he⟩
      simp only [dropArgs, decE_tag_app_beq e he, h4, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
    have h4' : tagW e = 4 := by simpa using h4
    by_cases hv1 : tierW e ≠ 0 ∧ rdW (m.arr64 CTL) 1 = 0
    · rw [daW.loop1.abort1 n m k e i hlt h4' hv1] at h; cases h
    by_cases hv2 : tcnt m APP (tierW e) ≤ idxA e
    · rw [daW.loop1.abort2 n m k e i hlt h4' hv1 hv2] at h; cases h
    rw [daW.loop1.arm2 n m k e i hlt h4' hv1 hv2] at h
    have hva := viewApp_ok m a hR e he ⟨hv1, UInt64.not_le.mp hv2⟩
    have hf := (view_app m a hR e he ⟨hv1, UInt64.not_le.mp hv2⟩ h4').2.1
    obtain ⟨hm, hrun, hw⟩ := ih n k _ (i + 1) r m' (by have := uint64_succ_toNat k i hlt; omega) hf h
    refine ⟨hm, ?_, hw⟩
    simp only [dropArgs, decE_tag_app_beq e he, h4', decide_true, ↓reduceIte, StateT.run_bind, viewApp_run,
      hva, except_ok_bind]
    exact hrun

/-- **`drop_args` as a run**: the memory and the state unchanged. -/
theorem callW_dropArgs (p : Prog) (hp : IotaProg' p) (n : Nat) (m : Mem) (a : AState) (hR : ArenaR m a)
    (k e : Word) (he : HW e) (r : List Word) (m' : Mem) (h : callW p n "drop_args" [k, e] m = some (r, m')) :
    m' = m ∧ (dropArgs k.toNat (decE e)).run a = .ok (decE (r.headD 0), a) ∧ HW (r.headD 0) := by
  obtain ⟨t, ht, -, hW⟩ := triple_of_callW (dropArgs_spec p hp n ⟨m, Locals.init []⟩ k e) h
  rw [ht] at hW
  cases n with
  | zero => simp [daW] at hW
  | succ n =>
    simp only [daW] at hW
    exact daW_ok m a hR k.toNat (n + 1) k e 0 r m' (by simp) he hW

/-- **`rule_body_at`'s model `rraW`** (generated), `inst_lp` through its run. -/
l_model ruleBodyAt_spec (p : Prog) (hp : IotaProg' p)
  fns [hp.ruleBodyAt ↦ rraW]
  specs [memoFindG_spec rrSch p _ hp.rrf n, memoPutG_spec rrSch p _ hp.rrp n, callW_spec p n "lam_body",
    callW_spec p n "inst_lp", callW_spec p n "fold_entry"]
  grind [arena_grind] finish [mvG]

theorem constTyAt_run_hit (cv : IConstantVal) (us : LsIdx) (a : AState) (r : EIdx)
    (h : a.caches.constTyC[(cv.name, us)]? = some r) : (constTyAt cv us).run a = .ok (r, a) := by
  simp [constTyAt, h, StateT.run_bind, StateT.run_get]; rfl

theorem constTyAt_run_miss (cv : IConstantVal) (us : LsIdx) (a a₁ : AState) (r : EIdx)
    (h : a.caches.constTyC[(cv.name, us)]? = none)
    (hi : (instLPFast coreWalkFuel cv.levelParams us cv.type).run a = .ok (r, a₁)) :
    (constTyAt cv us).run a = .ok (r, { a₁ with caches := { a₁.caches with
      constTyC := a₁.caches.constTyC.insert (cv.name, us) r } }) := by
  simp [constTyAt, h, StateT.run_bind, StateT.run_get, hi]
  rfl

/-- **`const_ty_at` refines `constTyAt`** (`inst_lp` as the hypothesis `InstLPOK`). -/
theorem constTyAt_refines' (p : Prog) (hp : IotaProg' p) (hlp : InstLPOK p) :
    ConstTyAtOK p := by
  intro n s₀ a₀ dn vis fe MM eb nn po pl ty us lps hS hnn hty hus hlps
  cases n with
  | zero => exact invoke_zero_triple
  | succ n =>
  refine triple_post (constTyAt_spec p hp (n + 1) s₀ nn po pl ty us) fun r s' ⟨hloc, hW⟩ => ⟨hloc, ?_⟩
  rw [ctaW.eq_2] at hW
  obtain ⟨h0, hW⟩ := of_ite_none hW
  have hf := memoRV_findP hS.core.ct nn us hnn hus h0
  by_cases h1 : (mfindG ctSch s₀.mem nn us).headD 0 ≠ 0
  · rw [ite_eq_left h1] at hW
    obtain ⟨hr, hm⟩ := Prod.mk.inj (Option.some.inj hW)
    obtain ⟨hv, hv32⟩ := hf.1 h1
    have hrun1 := constTyAt_run_hit ⟨decI nn, lps, decE ty⟩ (decI us) a₀ _ hv
    refine CoreRef.of_pure hS hrun1 hm.symm ?_ ?_
    · simp only [decH]; rw [← hr]; rfl
    · unfold ResH HW; rw [← hr]; exact hv32
  rw [ite_eq_right h1] at hW
  have hmiss := hf.2 (by simpa using h1)
  rcases hc : callW p n "inst_lp" [po, pl, us, ty] s₀.mem with _ | ⟨r₁, m₁⟩ <;>
    simp only [hc, ctaW.k_inst_lp.none, ctaW.k_inst_lp.eq_2, reduceCtorEq] at hW
  obtain ⟨hok, ⟨M', hS₁, hK, hSt⟩, hres, hr₁⟩ :=
    CoreSpec.of_callW (hlp n s₀ a₀ dn vis fe MM eb po pl us ty lps hS hty hus hlps) hc
  have hrunI := AM.run_of_ok _ _ hok
  have hrun2 := constTyAt_run_miss ⟨decI nn, lps, decE ty⟩ (decI us) a₀ _ _ hmiss hrunI
  rw [hres] at hrun2
  obtain ⟨h2, hW⟩ := of_ite_none hW
  cases hp : mputG ctSch m₁ nn us (r₁.headD 0) ((mfindG ctSch m₁ nn us).headD 0)
      ((mfindG ctSch m₁ nn us).tail.headD 0) with
  | none => rw [hp, ctaW.k_ct_put.none] at hW; cases hW
  | some m₂ =>
  rw [hp, ctaW.k_ct_put.arm1] at hW
  obtain ⟨hr, hm⟩ := Prod.mk.inj (Option.some.inj hW)
  have hs : msetG ctSch m₁ nn us (r₁.headD 0) = some m₂ := by rw [msetG_eq _ _ _ _ _ h2]; exact hp
  have hwv : HW (r₁.headD 0) := hr₁
  have hcore := hS₁.core.setCt nn us (r₁.headD 0) hnn hus hwv hs
  obtain ⟨hS₂, hSt₂⟩ := CoreS.setMemo ctSch _ hS₁
    (msetG_frame ctSch (coreSch_wf _ _ (by decide) (by decide)) _ _ _ _ _ hs)
    (by decide) (by decide) (by decide) (by decide) hcore rfl rfl
  refine CoreRef.of_run hrun2 (hm ▸ ⟨M', hS₂, hK, hSt.trans hSt₂⟩) ?_ ?_
  · simp only [decH]; rw [← hr]
  · unfold ResH HW; rw [← hr]; exact hwv

theorem ruleBodyAt_run_hit (rec ctor : NIdx) (lps : List NIdx) (rhs : EIdx) (rP nf : Nat) (us : LsIdx)
    (a : AState) (r : EIdx) (h : a.caches.ruleBodyC[(rec, ctor, us)]? = some r) :
    (ruleBodyAt rec ctor lps rhs rP nf us).run a = .ok (r, a) := by
  simp [ruleBodyAt, h, StateT.run_bind, StateT.run_get]; rfl

theorem ruleBodyAt_run_miss (rec ctor : NIdx) (lps : List NIdx) (rhs : EIdx) (rP nf : Nat) (us : LsIdx)
    (a a₁ a₂ : AState) (b i r : EIdx) (h : a.caches.ruleBodyC[(rec, ctor, us)]? = none)
    (hb : (lamBody (rP + nf) rhs).run a = .ok (b, a))
    (hi : (instLPFast coreWalkFuel lps us b).run a = .ok (i, a₁))
    (hf : (foldPrefixFast coreWalkFuel rec us rP i nf).run a₁ = .ok (r, a₂)) :
    (ruleBodyAt rec ctor lps rhs rP nf us).run a = .ok (r, { a₂ with caches := { a₂.caches with
      ruleBodyC := a₂.caches.ruleBodyC.insert (rec, ctor, us) r } }) := by
  simp [ruleBodyAt, h, StateT.run_bind, StateT.run_get, hb, except_ok_bind, hi, hf]
  rfl

/-- **`rule_body_at` refines `ruleBodyAt`** (`inst_lp` and `fold_entry` as the hypotheses
`InstLPOK`, `FoldPrefixOK`). -/
theorem ruleBodyAt_refines' (p : Prog) (hp : IotaProg' p) (hlp : InstLPOK p) (hfo : FoldPrefixOK p) :
    RuleBodyAtOK p := by
  intro n s₀ a₀ dn vis fe MM eb rec ctor po pl rhs rP nf us lps hS hrec hctor hrhs hus hlps
  cases n with
  | zero => exact invoke_zero_triple
  | succ n =>
  refine triple_post (ruleBodyAt_spec p hp (n + 1) s₀ rec ctor po pl rhs rP nf us) fun r s' ⟨hloc, hW⟩ => ⟨hloc,
    ?_⟩
  have hdk := rrKey_dk rec ctor us hctor hus
  rw [rraW.eq_2] at hW
  obtain ⟨h0, hW⟩ := of_ite_none hW
  have hf := memoRV_findR hS.core.rr rec (ctor ||| (us <<< 32)) hrec h0
  rw [hdk] at hf
  by_cases h1 : (mfindG rrSch s₀.mem rec (ctor ||| (us <<< 32))).headD 0 ≠ 0
  · rw [ite_eq_left h1] at hW
    obtain ⟨hr, hm⟩ := Prod.mk.inj (Option.some.inj hW)
    obtain ⟨hv, hv32⟩ := hf.1 h1
    have hrun1 := ruleBodyAt_run_hit (decI rec) (decI ctor) lps (decE rhs) rP.toNat nf.toNat (decI us) a₀ _ hv
    refine CoreRef.of_pure hS hrun1 hm.symm ?_ ?_
    · simp only [decH]; rw [← hr]; rfl
    · unfold ResH HW; rw [← hr]; exact hv32
  rw [ite_eq_right h1] at hW
  have hmiss := hf.2 (by simpa using h1)
  by_cases hov : rP + nf < rP
  · rw [ite_eq_left hov] at hW; cases hW
  rw [ite_eq_right hov] at hW
  have hk : (rP + nf).toNat = rP.toNat + nf.toNat := L.toNat_add_of_not_lt hov
  rcases hc0 : callW p n "lam_body" [rP + nf, rhs] s₀.mem with _ | ⟨rb, mb⟩ <;>
    simp only [hc0, rraW.k_lam_body.none, rraW.k_lam_body.eq_2, reduceCtorEq] at hW
  obtain ⟨hmb, hrunb, hwb⟩ := callW_lamBody p hp.lamBody n s₀.mem a₀ hS.arena.base _ rhs hrhs rb mb hc0
  rw [hk] at hrunb
  subst hmb
  rcases hc : callW p n "inst_lp" [po, pl, us, rb.headD 0] s₀.mem with _ | ⟨r₁, m₁⟩ <;>
    simp only [hc, rraW.k_inst_lp.none, rraW.k_inst_lp.eq_2, reduceCtorEq] at hW
  obtain ⟨hok, ⟨M', hS₁, hK, hSt⟩, hres, hr₁⟩ :=
    CoreSpec.of_callW (hlp n s₀ a₀ dn vis fe MM eb po pl us (rb.headD 0) lps hS hwb hus hlps) hc
  have hrunI := AM.run_of_ok _ _ hok
  rw [hres] at hrunI
  rcases hcf : callW p n "fold_entry" [rec, us, rP, r₁.headD 0, nf, 4000000000] m₁ with _ | ⟨r₂, m₂⟩ <;>
    simp only [hcf, rraW.k_fold_entry.none, rraW.k_fold_entry.eq_2, reduceCtorEq] at hW
  obtain ⟨hokF, ⟨M₂, hS₂, hK₂, hSt₂⟩, hresF, hr₂⟩ :=
    CoreSpec.of_callW (hfo n ⟨m₁, Locals.init []⟩ _ dn vis fe M' eb rec us rP (r₁.headD 0) nf hS₁ hrec hus hr₁) hcf
  have hrunF := AM.run_of_ok _ _ hokF
  rw [hresF] at hrunF
  have hrun2 := ruleBodyAt_run_miss (decI rec) (decI ctor) lps (decE rhs) rP.toNat nf.toNat (decI us) a₀ _ _ _ _ _
    hmiss hrunb hrunI hrunF
  simp only [decH] at hrun2
  obtain ⟨h2, hW⟩ := of_ite_none hW
  cases hp : mputG rrSch m₂ rec (ctor ||| (us <<< 32)) (r₂.headD 0)
      ((mfindG rrSch m₂ rec (ctor ||| (us <<< 32))).headD 0)
      ((mfindG rrSch m₂ rec (ctor ||| (us <<< 32))).tail.headD 0) with
  | none => rw [hp, rraW.k_rr_put.none] at hW; cases hW
  | some m₃ =>
  rw [hp, rraW.k_rr_put.arm1] at hW
  obtain ⟨hr, hm⟩ := Prod.mk.inj (Option.some.inj hW)
  have hs : msetG rrSch m₂ rec (ctor ||| (us <<< 32)) (r₂.headD 0) = some m₃ := by
    rw [msetG_eq _ _ _ _ _ h2]; exact hp
  have hwv : HW (r₂.headD 0) := hr₂
  have hcore := hS₂.core.setRr rec (ctor ||| (us <<< 32)) (r₂.headD 0) hrec hwv hs
  rw [hdk] at hcore
  obtain ⟨hS₃, hSt₃⟩ := CoreS.setMemo rrSch _ hS₂
    (msetG_frame rrSch (coreSch_wf _ _ (by decide) (by decide)) _ _ _ _ _ hs)
    (by decide) (by decide) (by decide) (by decide) hcore rfl rfl
  refine CoreRef.of_run hrun2 (hm ▸ ⟨M₂, hS₃, hK.trans hK₂, (hSt.trans hSt₂).trans hSt₃⟩) ?_ ?_
  · simp only [decH]; rw [← hr]
  · unfold ResH HW; rw [← hr]; exact hwv

/-! ## `pi_residual(e, ao, an)` -/

/-- **`pi_residual`'s model `pirW`** (generated): its loop `pirW.loop1` at L fuel `k` (each
iteration spends one unit, the callee runs at the rest): `none` the L code aborts or runs out of
fuel, `some ([0, 0], m)` the early `return (0, 0)`, `some ([1, e], m)` the loop's exit with
accumulator `e`. -/
l_model piResidual_spec (p : Prog) (hp : p.lookup "pi_residual" = some piResidualL)
  fns [hp ↦ pirW list]
  specs [callW_spec p n "inst_entry"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rd_spec, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  finish [tierW, idxW]

theorem piResidual_nil_run (e : EIdx) (a : AState) :
    (piResidual e []).run a = .ok (some e, a) := by
  simp [piResidual]; rfl

theorem piResidual_not_run (h a' : EIdx) (as : List EIdx) (a : AState) (ht : h.tag ≠ ETag.forallE) :
    (piResidual h (a' :: as)).run a = .ok (none, a) := by
  simp [piResidual, ht]; rfl

theorem piResidual_cons_run (h a' b b' : EIdx) (as : List EIdx) (a a₁ a₂ : AState)
    (res : Option EIdx) (ht : h.tag = ETag.forallE) (c : EIdx)
    (hv : a.store.viewBind h = some (c, b))
    (hi : (instantiate1Fast coreWalkFuel b a' 0).run a = .ok (b', a₁))
    (hr : (piResidual b' as).run a₁ = .ok (res, a₂)) :
    (piResidual h (a' :: as)).run a = .ok (res, a₂) := by
  simp only [piResidual, ht, beq_self_eq_true, ↓reduceIte, StateT.run_bind, L.Arena.viewBind_run, hv,
    except_ok_bind, hi, hr]

/-- **The `pi_residual` loop refines `piResidual`**, by induction on the remaining count. -/
theorem pirW_ok (p : Prog) (hinst : IotaInst1OK p) (dn : NIdx → Option ConLeche.Name) (vis : Word)
    (fe : IFEnv) (eb ao an : Word) (args : Array EIdx) :
    ∀ (K k : Nat) (m : Mem) (a : AState) (M : ModeMaps) (e i : Word) (L : List Word) (m' : Mem),
      an.toNat - i.toNat = K → i.toNat ≤ an.toNat → CoreS dn m a vis fe M eb → HW e →
      SpineR m ao an args → ao.toNat + an.toNat ≤ (spTop m).toNat →
      pirW.loop1 p k m e ao an i = some (L, m') →
      AM.ok (piResidual (decE e) (args.toList.drop i.toNat)) a ∧
      CoreAfter dn m m' (AM.st (piResidual (decE e) (args.toList.drop i.toNat)) a) vis fe M eb ∧
      AM.res (piResidual (decE e) (args.toList.drop i.toNat)) a = decOptR L ∧
      HW (L.headD 0) ∧ HW (L.tail.headD 0) := by
  intro K
  induction K with
  | zero =>
    intro k m a M e i L m' hK hi hS he hsp htop hL
    have hni : ¬ i < an := by
      intro h; have : i.toNat < an.toNat := h; omega
    cases k with
    | zero => simp [pirW.loop1] at hL
    | succ k =>
    rw [pirW.loop1.arm3 p k m e ao an i hni] at hL
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hL)
    have hdrop : args.toList.drop i.toNat = [] := by
      apply List.drop_eq_nil_of_le; simp [hsp.size]; omega
    rw [hdrop]
    obtain ⟨hok, hst, hres⟩ := AM.of_run_ok _ _ _ _ (piResidual_nil_run (decE e) a)
    refine ⟨hok, ?_, ?_, by simp [HW], he⟩
    · rw [hst]; exact ⟨M, hS, KeptAll.refl _ _, StackKept.refl _⟩
    · rw [hres]; simp [decOptR, decOpt]
  | succ K ih =>
    intro k m a M e i L m' hK hi hS he hsp htop hL
    have hlt : i < an := by
      have : i.toNat < an.toNat := by omega
      exact this
    have hlt' : i.toNat < an.toNat := hlt
    have hsz : i.toNat < args.size := by rw [hsp.size]; exact hlt'
    have hdrop : args.toList.drop i.toNat = args[i.toNat] :: args.toList.drop (i.toNat + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hsz)]; simp
    cases k with
    | zero => simp [pirW.loop1] at hL
    | succ k =>
    by_cases h6 : tagW e ≠ 6
    · rw [pirW.loop1.arm1 p k m e ao an i hlt h6] at hL
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hL)
      rw [hdrop]
      have htag : (decE e).tag ≠ ETag.forallE := fun h => h6 ((decE_tag_forallE e he).mp h)
      obtain ⟨hok, hst, hres⟩ := AM.of_run_ok _ _ _ _ (piResidual_not_run (decE e) _ _ a htag)
      refine ⟨hok, ?_, ?_, by simp [HW], by simp [HW]⟩
      · rw [hst]; exact ⟨M, hS, KeptAll.refl _ _, StackKept.refl _⟩
      · rw [hres]; simp [decOptR, decOpt]
    have h6' : tagW e = 6 := by simpa using h6
    by_cases hv1 : tierW e ≠ 0 ∧ rdW (m.arr64 CTL) 1 = 0
    · rw [pirW.loop1.abort1 p k m e ao an i hlt h6' hv1] at hL; cases hL
    by_cases hv2 : tcnt m FORALL (tierW e) ≤ idxW e
    · rw [pirW.loop1.abort2 p k m e ao an i hlt h6' hv1 hv2] at hL; cases hL
    rcases hc : callW p k "inst_entry"
        [tfld m FORALL (tierW e) (idxW e) 1, rdW (m.arr64 SPN) (ao + i), 0] m with _ | ⟨r₁, m₁⟩
    · rw [pirW.loop1.arm2 p k m e ao an i hlt h6' hv1 hv2, hc, pirW.k_inst_entry.none] at hL; cases hL
    rw [pirW.loop1.arm2 p k m e ao an i hlt h6' hv1 hv2, hc, pirW.k_inst_entry.arm1] at hL
    obtain ⟨hvb, hbw, -⟩ := view_forall m a hS.arena.base e he ⟨hv1, UInt64.not_le.mp hv2⟩ h6'
    have hvb' := viewBind_forall m a hS.arena.base e he ⟨hv1, UInt64.not_le.mp hv2⟩ h6'
    obtain ⟨hrunT, ⟨M₁, hS₁, hK₁, hSt₁⟩, hr₁⟩ := CoreSpec.run
      (hinst k ⟨m, Locals.init []⟩ a dn vis fe M eb _ (rdW (m.arr64 SPN) (ao + i)) 0 hS (by
        have := (view_forall m a hS.arena.base e he ⟨hv1, UInt64.not_le.mp hv2⟩ h6').2.2
        exact this)) hc
    have hsp₁ : SpineR m₁ ao an args := hsp.keep hSt₁.size hSt₁.below htop hS.spn
    have htop₁ : ao.toNat + an.toNat ≤ (spTop m₁).toNat := by rw [hSt₁.1]; exact htop
    have h1 : (i + 1).toNat = i.toNat + 1 := uint64_succ_toNat an i hlt
    obtain ⟨hok2, ⟨M₂, hS₂, hK₂, hSt₂⟩, hres2, hL1, hL2⟩ :=
      ih k m₁ (AM.st (instantiate1Fast coreWalkFuel (decE (tfld m FORALL (tierW e) (idxW e) 1))
        (decE (rdW (m.arr64 SPN) (ao + i))) (UInt64.toNat 0)) a) M₁ (r₁.headD 0) (i + 1) L m'
        (by omega) (by omega) hS₁ hr₁ hsp₁ htop₁ hL
    have hget : args[i.toNat] = decE (rdW (m.arr64 SPN) (ao + i)) := by
      have := hsp.get i.toNat hsz
      simpa [spW] using this
    have hrunR := AM.run_of_ok _ _ hok2
    rw [h1] at hrunR
    have hrun := piResidual_cons_run (decE e) args[i.toNat] (decE (tfld m FORALL (tierW e) (idxW e) 1))
      (decH r₁) (args.toList.drop (i.toNat + 1)) a _ _ _ ((decE_tag_forallE e he).mpr h6') _ hvb'
      (by rw [hget]; exact hrunT) hrunR
    rw [h1] at hS₂ hres2
    rw [hdrop]
    obtain ⟨hokF, hstF, hresF⟩ := AM.of_run_ok _ _ _ _ hrun
    refine ⟨hokF, ⟨M₂, ?_, hK₁.trans hK₂, hSt₁.trans hSt₂⟩, ?_, hL1, hL2⟩
    · rw [hstF]; exact hS₂
    · rw [hresF]; exact hres2

/-- **`pi_residual` refines `piResidual`.** Statement change: `PiResidualOK` plus
`ao + an ≤ spTop` (the argument slice lies below the stack top, so the `inst_entry` calls, which
may use the stack above it, leave it alone). -/
theorem piResidual_refines (p : Prog) (hp : IotaProg' p) (hi1 : IotaInst1OK p) :
    ∀ (n : Nat) (s₀ : St) (a₀ : AState) (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv)
    (MM : ModeMaps) (eb e ao an : Word) (args : Array EIdx), CoreS dn s₀.mem a₀ vis fe MM eb →
    HW e → SpineR s₀.mem ao an args → ao.toNat + an.toNat ≤ (spTop s₀.mem).toNat →
    CoreSpec p n "pi_residual" [e, ao, an] (piResidual (decE e) args.toList) decOptR s₀ a₀ dn vis fe
      MM eb ResW := by
  intro n s₀ a₀ dn vis fe MM eb e ao an args hS he hsp htop
  cases n with
  | zero => exact invoke_zero_triple
  | succ n =>
  refine triple_post (piResidual_spec p hp.piResidual (n + 1) s₀ e ao an) fun r s' ⟨hloc, hW⟩ => ⟨hloc,
    ?_⟩
  rw [pirW.arm1] at hW
  obtain ⟨hok, hca, hres, hL1, hL2⟩ := pirW_ok p hi1 dn vis fe eb ao an args
    (an.toNat - (0 : Word).toNat) (n + 1) s₀.mem a₀ MM e 0 r s'.mem rfl (by simp) hS he hsp htop hW
  refine ⟨hok, ?_, ?_, ⟨hL1, hL2⟩⟩
  · simpa using hca
  · simpa using hres

end L.Arena
