module

public import ConAgua.Arena.ConstsResolveFRefine
import ConAgua.Arena.FVarRangeRefine
import ConAgua.Arena.InferLeaves
import ConAgua.Arena.WhnfIotaRefine
import ConAgua.L.WordOff
import ConAgua.Arena.IndRealFvt
import ConAgua.Arena.LitView
import ConAgua.Arena.EnvFlags

@[expose] public section

/-!
# `consts_resolve_ffast` refines `constsResolveFFast`: the walk (lane `tails`)

The relational half of `ConstsResolveFRefine.lean`: the leaves (`cr_leaf` is the twin's
`constsResolve` at one node), the memoized walk `crf_go` by induction on L's fuel, the entry.
-/

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Stubs

open L.Arena L.Ind

/-- **`e_view` answers tag `8` only at a `lit` handle**, below `2^32`, past the view checks. -/
theorem eViewW_lit (m : Mem) (h : Word) (hne : eViewW m h ≠ []) (h8 : (eViewW m h).headD 0 = 8) :
    tagW h = 8 ∧ h.toNat < 2 ^ 32 ∧ ¬ (tierW h ≠ 0 ∧ rdW (m.arr64 CTL) 1 = 0) ∧
      ¬ tcnt m LIT (tierW h) ≤ idxW h := by
  unfold eViewW at hne h8
  by_cases c : (4294967295 : Word) < h
  · simp [c] at hne
  have hh : h.toNat < 2 ^ 32 := by
    have : ¬ (4294967295 : Nat) < h.toNat := c
    omega
  simp only [c, ite_false] at hne h8
  by_cases hs : tierW h ≠ 0 ∧ rdW (m.arr64 CTL) 1 = 0
  · simp [hs] at hne
  simp only [hs, ite_false] at hne h8
  by_cases g0 : tagW h = 0
  · simp only [g0, ite_true] at hne h8
    by_cases cc : tcnt m BVAR (tierW h) ≤ idxW h
    · simp [cc] at hne
    · simp [cc] at h8
  simp only [g0, ite_false] at hne h8
  by_cases g1 : tagW h = 1
  · simp only [g1, ite_true] at hne h8
    by_cases cc : tcnt m FVAR (tierW h) ≤ idxW h
    · simp [cc] at hne
    · simp [cc] at h8
  simp only [g1, ite_false] at hne h8
  by_cases g2 : tagW h = 2
  · simp only [g2, ite_true] at hne h8
    by_cases cc : tcnt m SORT (tierW h) ≤ idxW h
    · simp [cc] at hne
    · simp [cc] at h8
  simp only [g2, ite_false] at hne h8
  by_cases g3 : tagW h = 3
  · simp only [g3, ite_true] at hne h8
    by_cases cc : tcnt m CONST (tierW h) ≤ idxW h
    · simp [cc] at hne
    · simp [cc] at h8
  simp only [g3, ite_false] at hne h8
  by_cases g4 : tagW h = 4
  · simp only [g4, ite_true] at hne h8
    by_cases cc : tcnt m APP (tierW h) ≤ idxA h
    · simp [cc] at hne
    · simp [cc] at h8
  simp only [g4, ite_false] at hne h8
  by_cases g5 : tagW h = 5
  · simp only [g5, ite_true] at hne h8
    by_cases cc : tcnt m LAM (tierW h) ≤ idxW h
    · simp [cc] at hne
    · simp [cc] at h8
  simp only [g5, ite_false] at hne h8
  by_cases g6 : tagW h = 6
  · simp only [g6, ite_true] at hne h8
    by_cases cc : tcnt m FORALL (tierW h) ≤ idxW h
    · simp [cc] at hne
    · simp [cc] at h8
  simp only [g6, ite_false] at hne h8
  by_cases g7 : tagW h = 7
  · simp only [g7, ite_true] at hne h8
    by_cases cc : tcnt m LET (tierW h) ≤ idxW h
    · simp [cc] at hne
    · simp [cc] at h8
  simp only [g7, ite_false] at hne h8
  by_cases g8 : tagW h = 8
  · simp only [g8, ite_true] at hne
    by_cases cc : tcnt m LIT (tierW h) ≤ idxW h
    · simp [cc] at hne
    · exact ⟨g8, hh, hs, cc⟩
  simp only [g8, ite_false] at hne h8
  by_cases g9 : tagW h = 9
  · simp only [g9, ite_true] at hne h8
    by_cases cc : tcnt m PROJ (tierW h) ≤ idxW h
    · simp [cc] at hne
    · simp [cc] at h8
  simp [g9] at hne

theorem pinsFound_nat (fe : IFEnv) (m : Mem) :
    pinsFound fe m [1, 2, 3] = ((fe.find? (decI (pinW m 2))).isSome &&
      (fe.find? (decI (pinW m 3))).isSome && (fe.find? (decI (pinW m 4))).isSome) := by
  simp [pinsFound, Bool.and_assoc]

theorem ite01_ne0 (b : Bool) : ((if b = true then (1 : Word) else 0) ≠ 0) = (b = true) := by
  cases b <;> decide

theorem ite_some01 (c : Prop) [Decidable c] (m : Mem) :
    (if c then some ([(1 : Word)], m) else some ([0], m)) = some ([if c then 1 else 0], m) := by
  split <;> rfl

/-! ## The memo -/

theorem crSch_wf : crSch.WF := ⟨by decide, by decide⟩

/-- A memo slot's value word and the twin's Bool. -/
def CrV (_ : Mem) (w : Word) (b : Bool) : Prop := w = if b then 1 else 0

/-- **The walk memo**: `CRM` against the twin's threaded `Std.HashMap EIdx Bool`. -/
def CrR (m : Mem) (memo : Std.HashMap EIdx Bool) : Prop := MemoRV crSch bmKey CrV m memo

/-- The walk's write set. -/
abbrev CrFrame (m m' : Mem) : Prop := MemFrame [CRM] [158, 159] m m'

theorem crV_stable : VStable crSch CrV := fun _ _ _ _ _ h => h

theorem StageR.crf {vis : Word} {fe : IFEnv} {m m' : Mem}
    {a : AState} (hS : StageR vis fe m a) (hf : CrFrame m m') :
    StageR vis fe m' a ∧ IWGrow m m' :=
  L.Ind.StageR.frame_hi hS hf (by simp [CRM]) (by simp) (by simp [IW, CRM]) (by simp)

/-- What the walk's call at L fuel `n` says: the twin's walk at the counter's fuel, from the
related memo, reads only and answers the word, with the memo related after. -/
def CrfOK (p : Prog) (_dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv) (n : Nat) :
    Prop :=
  ∀ (m m' : Mem) (a : AState) (memo : Std.HashMap EIdx Bool) (f h : Word) (r : List Word),
    StageR vis fe m a → CrR m memo → h.toNat < 2 ^ 32 →
    callW p n "crf_go" [vis, f, h] m = some (r, m') →
    ∃ b memo', (constsResolveFGo fe memo f.toNat (decE h)).run a = .ok ((b, memo'), a) ∧
      CrR m' memo' ∧ CrFrame m m' ∧ r.headD 0 = if b then 1 else 0

theorem ite_and (b c : Bool) :
    (if (if b then (1 : Word) else 0) ≠ 0 ∧ (if c then (1 : Word) else 0) ≠ 0 then (1 : Word) else 0) =
      if (b && c) then 1 else 0 := by
  cases b <;> cases c <;> rfl

theorem ite_and3 (b c d : Bool) :
    (if (if b then (1 : Word) else 0) ≠ 0 ∧ (if c then (1 : Word) else 0) ≠ 0 ∧
      (if d then (1 : Word) else 0) ≠ 0 then (1 : Word) else 0) = if (b && c && d) then 1 else 0 := by
  cases b <;> cases c <;> cases d <;> rfl

section rel
variable {p : Prog} (hp : CrfProg p) {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv}
include hp

/-- **`cr_lit_pins(vis)` as a call**: memory unchanged, the flag set, the word the twin's `Nat`
literal guard (`Nat`'s three pins found). -/
theorem clp_callW {n : Nat} {m m' : Mem} {a : AState} {r : List Word}
    (hS : StageR vis fe m a) (hc : callW p n "cr_lit_pins" [vis] m = some (r, m')) :
    m' = m ∧ pinW m 0 ≠ 0 ∧ r.headD 0 = if pinsFound fe m [1, 2, 3] then 1 else 0 := by
  cases n with
  | zero => rw [callW_zero] at hc; cases hc
  | succ n =>
  have hW := callW_model (M := fun mm => clpW p n mm vis) (clp_spec p hp n · vis) hc
  unfold clpW at hW
  obtain ⟨r1, hW, hf, h1⟩ := pf_bind hp hS (by decide) hW
  obtain ⟨r2, hW, -, h2⟩ := pf_bind hp hS (by decide) hW
  obtain ⟨r3, hW, -, h3⟩ := pf_bind hp hS (by decide) hW
  simp only [h1, h2, h3, ite01_ne0, ← Bool.and_eq_true, ite_some01] at hW ⊢
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hW)
  exact ⟨rfl, hf, by simp [pinsFound]⟩

/-- **`cr_leaf` at a leaf's view is `constsResolve`**: memory unchanged, the twin's walk at the
node reads only, and the word is its answer. -/
theorem cl_callW {n : Nat} {m m' : Mem} {a : AState} {h : Word} {r : List Word} {v : ENodeView}
    (hS : StageR vis fe m a) (hh : h.toNat < 2 ^ 32) (hne : eViewW m h ≠ [])
    (hv : a.store.view (decE h) = some v) (hR : ViewR (eViewW m h) v)
    (hleaf : (eViewW m h).headD 0 = 0 ∨ (eViewW m h).headD 0 = 2 ∨ (eViewW m h).headD 0 = 3 ∨
      (eViewW m h).headD 0 = 8)
    (hc : callW p n "cr_leaf" [vis, (eViewW m h).headD 0, (eViewW m h).tail.headD 0, h] m =
      some (r, m')) :
    m' = m ∧ ∃ b, (constsResolve fe coreWalkFuel (decE h)).run a = .ok (b, a) ∧
      r.headD 0 = if b then 1 else 0 := by
  cases n with
  | zero => rw [callW_zero] at hc; cases hc
  | succ n =>
  have hW := callW_model (M := fun mm => clW p n mm vis ((eViewW m h).headD 0)
    ((eViewW m h).tail.headD 0) h) (cl_spec p hp n · vis _ _ h) hc
  rw [show coreWalkFuel = 3999999999 + 1 from rfl, constsResolve, StateT.run_bind,
    view_run (decE h) a v hv, except_ok_bind]
  cases v with
  | bvar i =>
    have hg : (eViewW m h).headD 0 = 0 := hR.1
    rw [hg] at hW
    simp only [clW, show (0 : Word) ≠ 8 by decide, show (0 : Word) ≠ 3 by decide, ite_false,
      Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    exact ⟨rfl, true, rfl, rfl⟩
  | sort u =>
    have hg : (eViewW m h).headD 0 = 2 := hR.1
    rw [hg] at hW
    simp only [clW, show (2 : Word) ≠ 8 by decide, show (2 : Word) ≠ 3 by decide, ite_false,
      Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    exact ⟨rfl, true, rfl, rfl⟩
  | const nn us =>
    obtain ⟨hg, hx, hxn, -, -⟩ := hR
    rw [hg] at hW
    simp only [clW, show (3 : Word) ≠ 8 by decide, ite_false, ite_true] at hW
    rw [L.getD_one] at hx hxn
    cases he : callW p n "env_find" [(eViewW m h).tail.headD 0, vis] m with
    | none => rw [he] at hW; cases hW
    | some q =>
    obtain ⟨re, me⟩ := q
    rw [he, bW_some, Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    obtain ⟨rfl, hval⟩ := envFind_callW hp hS.check.env hx he
    rw [hxn] at hval
    exact ⟨rfl, _, rfl, hval⟩
  | lit l =>
    have hg : (eViewW m h).headD 0 = 8 := hR
    obtain ⟨h8, -, hs, hcc⟩ := eViewW_lit m h hne hg
    obtain ⟨k0, k1, k2, hk⟩ := lit_view_kind m a hS.check.arena.base h hh
      ⟨hs, UInt64.not_le.mp hcc⟩ h8
    rw [hg] at hW
    simp only [clW, hs, hcc, ↓reduceIte] at hW
    have hE := hS.check.env
    rcases hk with hk | hk | hk
    · -- a numeral: `cr_lit_pins`
      obtain ⟨N, hN, -⟩ := k0 hk
      rw [hv] at hN; cases hN
      simp only [hk, ↓reduceIte] at hW
      cases hl : callW p n "cr_lit_pins" [vis] m with
      | none => simp only [ntBW, hl] at hW; cases hW
      | some q =>
      obtain ⟨rl, ml⟩ := q
      simp only [ntBW, hl, Option.some.injEq, Prod.mk.injEq] at hW
      obtain ⟨rfl, rfl⟩ := hW
      obtain ⟨rfl, h0, hval⟩ := clp_callW hp hS hl
      have hF := hS.check.pins.full h0
      refine ⟨rfl, _, ?_, by rw [List.headD_cons]; exact hval.trans (by rw [pinsFound_nat])⟩
      simp [pinNat, pinNatZero, pinNatSucc, PIN_NAT, PIN_NAT_ZERO, PIN_NAT_SUCC,
        StateT.run_bind, pinAt_run hF, except_ok_bind]
      rfl
    -- a string or byte array literal: `lits_stored` over `0‥3`, `3‥12` (and `12‥14` for a string)
    all_goals
      have hk0 : tfld m LIT (tierW h) (idxW h) 0 ≠ 0 := by rw [hk]; decide
      simp only [hk0, ↓reduceIte] at hW
      obtain ⟨⟨r2, m2⟩, h2⟩ : ∃ q, callW p n "lits_stored" [vis, 0, 3] m = some q := by
        cases h2 : callW p n "lits_stored" [vis, 0, 3] m with
        | none => simp only [ntBW, h2] at hW; cases hW
        | some q => exact ⟨q, rfl⟩
      obtain ⟨hm2, e2, -⟩ := litsStored_call hp.erg hp.brg hp.ef hp.ls hE (by decide) h2
      subst m2
      simp only [ntBW, h2, UInt64.reduceToNat] at hW e2
    · -- a string: `0‥3`, `3‥12`, `12‥14`
      obtain ⟨s, hs', -⟩ := k1 hk
      rw [hv] at hs'; cases hs'
      have hb : fe.strLitStoredBy =
          (fe.litsStored 0 3 && fe.litsStored 3 12 && fe.litsStored 12 14) := rfl
      by_cases z2 : r2.headD 0 = 0
      · simp only [z2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hW
        obtain ⟨rfl, rfl⟩ := hW
        rw [z2] at e2
        refine ⟨rfl, fe.strLitStoredBy, rfl, ?_⟩
        rw [hb, ← e2]; rfl
      simp only [z2, ↓reduceIte] at hW
      cases h3 : callW p n "lits_stored" [vis, 3, 12] m with
      | none => simp only [h3] at hW; cases hW
      | some q3 =>
      obtain ⟨r3, m3⟩ := q3
      obtain ⟨hm3, e3, -⟩ := litsStored_call hp.erg hp.brg hp.ef hp.ls hE (by decide) h3
      subst m3
      simp only [h3, UInt64.reduceToNat, hk, show (1 : Word) ≠ 2 by decide, or_false] at hW e3
      have f2 : fe.litsStored 0 3 = true := by rw [← e2]; simpa using z2
      by_cases z3 : r3.headD 0 = 0
      · simp only [z3, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hW
        obtain ⟨rfl, rfl⟩ := hW
        rw [z3] at e3
        refine ⟨rfl, fe.strLitStoredBy, rfl, ?_⟩
        rw [hb, f2, ← e3]; rfl
      simp only [z3, ↓reduceIte] at hW
      cases h4 : callW p n "lits_stored" [vis, 12, 14] m with
      | none => simp only [h4] at hW; cases hW
      | some q4 =>
      obtain ⟨r4, m4⟩ := q4
      obtain ⟨hm4, e4, o4⟩ := litsStored_call hp.erg hp.brg hp.ef hp.ls hE (by decide) h4
      subst m4
      simp only [h4, UInt64.reduceToNat, Option.some.injEq, Prod.mk.injEq] at hW e4
      obtain ⟨rfl, rfl⟩ := hW
      have f3 : fe.litsStored 3 12 = true := by rw [← e3]; simpa using z3
      refine ⟨rfl, fe.strLitStoredBy, rfl, ?_⟩
      rw [hb, f2, f3, ← e4, List.headD_cons]
      rcases o4 with o | o <;> rw [o] <;> rfl
    · -- a byte array: `0‥3`, `3‥12`
      obtain ⟨b, hb', -⟩ := k2 hk
      rw [hv] at hb'; cases hb'
      have hb : fe.byteLitStoredBy = (fe.litsStored 0 3 && fe.litsStored 3 12) := rfl
      by_cases z2 : r2.headD 0 = 0
      · simp only [z2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hW
        obtain ⟨rfl, rfl⟩ := hW
        rw [z2] at e2
        refine ⟨rfl, fe.byteLitStoredBy, rfl, ?_⟩
        rw [hb, ← e2]; rfl
      simp only [z2, ↓reduceIte] at hW
      cases h3 : callW p n "lits_stored" [vis, 3, 12] m with
      | none => simp only [h3] at hW; cases hW
      | some q3 =>
      obtain ⟨r3, m3⟩ := q3
      obtain ⟨hm3, e3, o3⟩ := litsStored_call hp.erg hp.brg hp.ef hp.ls hE (by decide) h3
      subst m3
      simp only [h3, UInt64.reduceToNat, hk, or_true, ↓reduceIte, Option.some.injEq,
        Prod.mk.injEq] at hW e3
      obtain ⟨rfl, rfl⟩ := hW
      have f2 : fe.litsStored 0 3 = true := by rw [← e2]; simpa using z2
      refine ⟨rfl, fe.byteLitStoredBy, rfl, ?_⟩
      rw [hb, f2, ← e3, List.headD_cons]
      rcases o3 with o | o <;> rw [o] <;> rfl

  | fvar i ty => have := hR.1; rw [this] at hleaf; simp at hleaf
  | app f x => have := hR.1; rw [this] at hleaf; simp at hleaf
  | lam t b => have := hR.1; rw [this] at hleaf; simp at hleaf
  | forallE t b => have := hR.1; rw [this] at hleaf; simp at hleaf
  | letE t x b => have := hR.1; rw [this] at hleaf; simp at hleaf
  | proj s i e => have := hR.1; rw [this] at hleaf; simp at hleaf

/-- **The tail**: probe, record `w` (the twin's `b`), return it. -/
theorem crfT_callW {n : Nat} {m m' : Mem} {memo : Std.HashMap EIdx Bool} {h w : Word}
    {b : Bool} {r : List Word} (hM : CrR m memo) (hh : h.toNat < 2 ^ 32) (hw : w = if b then 1 else 0)
    (hc : crfW.j1 p n h w m = some (r, m')) :
    r = [w] ∧ CrR m' (memo.insert (decE h) b) ∧ CrFrame m m' := by
  unfold crfW.j1 at hc
  rcases hf : callW p n "crm_find" [h, 0] m with _ | ⟨rf, mf⟩
    <;> simp only [hf, reduceCtorEq, bW_none, bW_some] at hc
  obtain ⟨hmf, -, rfl⟩ := callW_memoFind hp.find hf; subst mf
  cases hp' : callW p n "crm_put" [h, 0, w, (mfindG crSch m h 0).headD 0,
      (mfindG crSch m h 0).tail.headD 0] m with
  | none => rw [hp'] at hc; cases hc
  | some q =>
  obtain ⟨rp, mp⟩ := q
  rw [hp', bW_some, Option.some.injEq, Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl⟩ := hc
  have hs := callW_memoSet hp.find hp.put hf hp'
  refine ⟨rfl, ?_, ?_⟩
  · exact memoRV_set crSch crSch_wf bmKey CrV crV_stable m memo hM h 0 w ⟨hh, rfl⟩ b hw _ hs
  · exact (msetG_frame crSch crSch_wf m _ h 0 w hs).mono (by simp [CRM]) (by simp)

omit hp in
theorem j1_ite (c : Prop) [Decidable c] (n : Nat) (h : Word) (m : Mem) :
    (if c then crfW.j1 p n h 1 m else crfW.j1 p n h 0 m) = crfW.j1 p n h (if c then 1 else 0) m := by
  split <;> rfl

theorem crf_step (n : Nat) (ih : CrfOK p dn vis fe n) : CrfOK p dn vis fe (n + 1) := by
  intro m m' a memo f h r hS hM hh hc
  have hW := callW_model (M := fun mm => crfW p n mm vis f h) (crf_spec p hp n · vis f h) hc
  unfold crfW at hW
  by_cases hf : f = 0
  · rw [ite_eq_left hf] at hW; cases hW
  rw [ite_eq_right hf] at hW
  rcases hv : callW p n "e_view" [h] m with _ | ⟨rv, mv⟩
    <;> simp only [hv, reduceCtorEq, bW_none, bW_some] at hW
  obtain ⟨s', hmv, hs', hne, hrv⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (eView_spec p hp.view n _ h) hv
  subst hs'
  simp only at hmv hrv
  subst hmv hrv
  obtain ⟨v, hview, hR⟩ := eViewW_ok m a hS.check.arena.base h hne
  rw [L.toNat_eq_toNat_sub_one_add_one f hf, constsResolveFGo, StateT.run_bind, view_run (decE h) a v hview,
    except_ok_bind]
  cases v with
  | bvar _ | sort _ | const _ _ | lit _ =>
    have hg := (by first | exact hR.1 | exact hR : (eViewW m h).headD 0 = _)
    rw [ite_eq_left (by rw [hg]; decide)] at hW
    rcases hl : callW p n "cr_leaf" [vis, (eViewW m h).headD 0, (eViewW m h).tail.headD 0, h] m with _ | ⟨rl, ml⟩
      <;> simp only [hl, reduceCtorEq, bW_none, bW_some, Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    obtain ⟨rfl, b, hb, hres⟩ := cl_callW hp hS hh hne hview hR (by rw [hg]; decide) hl
    refine ⟨b, memo, ?_, hM, MemFrame.refl _ _ _, hres⟩
    simp only [StateT.run_bind, hb, except_ok_bind]; rfl
  | fvar i ty =>
    obtain ⟨hg, -, hb1, hd1⟩ := hR
    rw [L.getD_two] at hb1 hd1
    rw [ite_eq_right (by rw [hg]; decide)] at hW
    rcases hfd : callW p n "crm_find" [h, 0] m with _ | ⟨rf, mf⟩
      <;> simp only [hfd, reduceCtorEq, bW_none, bW_some] at hW
    obtain ⟨hmf, hne', rfl⟩ := callW_memoFind hp.find hfd; subst mf
    by_cases hhit : (mfindG crSch m h 0).headD 0 ≠ 0
    · rw [ite_eq_left hhit, Option.some.injEq, Prod.mk.injEq] at hW
      obtain ⟨rfl, rfl⟩ := hW
      obtain ⟨bv, hbv, hw⟩ := memoRV_hit crSch bmKey CrV m memo hM h 0 hne' hhit ⟨hh, rfl⟩
      refine ⟨bv, memo, ?_, hM, MemFrame.refl _ _ _, hw⟩
      change memo[decE h]? = some bv at hbv
      simp only [hbv]; rfl
    rw [ite_eq_right hhit] at hW
    have hmiss : memo[decE h]? = none :=
      memoRV_miss crSch bmKey CrV m memo hM h 0 ⟨hh, rfl⟩ hne' (by simpa using hhit)
    rw [ite_eq_left hg] at hW
    rcases h1 : callW p n "crf_go" [vis, f - 1, (eViewW m h).tail.tail.headD 0] m with _ | ⟨ra, ma⟩
      <;> simp only [h1, reduceCtorEq, bW_none, bW_some] at hW
    obtain ⟨b1, memo1, hr1, hM1, hF1, hres1⟩ := ih m ma a memo (f - 1) _ ra hS hM hb1 h1
    obtain ⟨rfl, hM2, hF2⟩ := crfT_callW hp hM1 hh hres1 hW
    refine ⟨b1, memo1.insert (decE h) b1, ?_, hM2, hF1.trans hF2, hres1⟩
    rw [← hd1]
    simp only [hmiss, StateT.run_bind, hr1, except_ok_bind]; rfl
  | app _ _ | lam _ _ | forallE _ _ =>
    obtain ⟨hg, hb1, hd1, hb2, hd2⟩ := hR
    rw [L.getD_one] at hb1 hd1
    rw [L.getD_two] at hb2 hd2
    rw [ite_eq_right (by rw [hg]; decide)] at hW
    rcases hfd : callW p n "crm_find" [h, 0] m with _ | ⟨rf, mf⟩
      <;> simp only [hfd, reduceCtorEq, bW_none, bW_some] at hW
    obtain ⟨hmf, hne', rfl⟩ := callW_memoFind hp.find hfd; subst mf
    by_cases hhit : (mfindG crSch m h 0).headD 0 ≠ 0
    · rw [ite_eq_left hhit, Option.some.injEq, Prod.mk.injEq] at hW
      obtain ⟨rfl, rfl⟩ := hW
      obtain ⟨bv, hbv, hw⟩ := memoRV_hit crSch bmKey CrV m memo hM h 0 hne' hhit ⟨hh, rfl⟩
      refine ⟨bv, memo, ?_, hM, MemFrame.refl _ _ _, hw⟩
      change memo[decE h]? = some bv at hbv
      simp only [hbv]; rfl
    rw [ite_eq_right hhit] at hW
    have hmiss : memo[decE h]? = none :=
      memoRV_miss crSch bmKey CrV m memo hM h 0 ⟨hh, rfl⟩ hne' (by simpa using hhit)
    rw [ite_eq_right (by rw [hg]; decide), ite_eq_left (by rw [hg]; decide)] at hW
    rcases h1 : callW p n "crf_go" [vis, f - 1, (eViewW m h).tail.headD 0] m with _ | ⟨ra, ma⟩
      <;> simp only [h1, reduceCtorEq, bW_none, bW_some] at hW
    obtain ⟨b1, memo1, hr1, hM1, hF1, hres1⟩ := ih m ma a memo (f - 1) _ ra hS hM hb1 h1
    have hS1 := (StageR.crf hS hF1).1
    rcases h2 : callW p n "crf_go" [vis, f - 1, (eViewW m h).tail.tail.headD 0] ma with _ | ⟨rb, mb⟩
      <;> simp only [h2, reduceCtorEq, bW_none, bW_some] at hW
    obtain ⟨b2, memo2, hr2, hM2, hF2, hres2⟩ := ih ma mb a memo1 (f - 1) _ rb hS1 hM1 hb2 h2
    rw [hres1, hres2, j1_ite, ite_and] at hW
    obtain ⟨rfl, hM3, hF3⟩ := crfT_callW hp hM2 hh rfl hW
    refine ⟨b1 && b2, memo2.insert (decE h) (b1 && b2), ?_, hM3, (hF1.trans hF2).trans hF3, rfl⟩
    rw [← hd1, ← hd2]
    simp only [hmiss, StateT.run_bind, hr1, hr2, except_ok_bind]; rfl
  | letE t x bd =>
    obtain ⟨hg, hb1, hd1, hb2, hd2, hb3, hd3⟩ := hR
    rw [L.getD_one] at hb1 hd1
    rw [L.getD_two] at hb2 hd2
    rw [L.getD_three] at hb3 hd3
    rw [ite_eq_right (by rw [hg]; decide)] at hW
    rcases hfd : callW p n "crm_find" [h, 0] m with _ | ⟨rf, mf⟩
      <;> simp only [hfd, reduceCtorEq, bW_none, bW_some] at hW
    obtain ⟨hmf, hne', rfl⟩ := callW_memoFind hp.find hfd; subst mf
    by_cases hhit : (mfindG crSch m h 0).headD 0 ≠ 0
    · rw [ite_eq_left hhit, Option.some.injEq, Prod.mk.injEq] at hW
      obtain ⟨rfl, rfl⟩ := hW
      obtain ⟨bv, hbv, hw⟩ := memoRV_hit crSch bmKey CrV m memo hM h 0 hne' hhit ⟨hh, rfl⟩
      refine ⟨bv, memo, ?_, hM, MemFrame.refl _ _ _, hw⟩
      change memo[decE h]? = some bv at hbv
      simp only [hbv]; rfl
    rw [ite_eq_right hhit] at hW
    have hmiss : memo[decE h]? = none :=
      memoRV_miss crSch bmKey CrV m memo hM h 0 ⟨hh, rfl⟩ hne' (by simpa using hhit)
    rw [ite_eq_right (by rw [hg]; decide), ite_eq_right (by rw [hg]; decide),
      ite_eq_left (by rw [hg])] at hW
    rcases h1 : callW p n "crf_go" [vis, f - 1, (eViewW m h).tail.headD 0] m with _ | ⟨ra, ma⟩
      <;> simp only [h1, reduceCtorEq, bW_none, bW_some] at hW
    obtain ⟨b1, memo1, hr1, hM1, hF1, hres1⟩ := ih m ma a memo (f - 1) _ ra hS hM hb1 h1
    have hS1 := (StageR.crf hS hF1).1
    rcases h2 : callW p n "crf_go" [vis, f - 1, (eViewW m h).tail.tail.headD 0] ma with _ | ⟨rb, mb⟩
      <;> simp only [h2, reduceCtorEq, bW_none, bW_some] at hW
    obtain ⟨b2, memo2, hr2, hM2, hF2, hres2⟩ := ih ma mb a memo1 (f - 1) _ rb hS1 hM1 hb2 h2
    have hS2 := (StageR.crf hS1 hF2).1
    rcases h3 : callW p n "crf_go" [vis, f - 1, (eViewW m h).tail.tail.tail.headD 0] mb with _ | ⟨rc, mc⟩
      <;> simp only [h3, reduceCtorEq, bW_none, bW_some] at hW
    obtain ⟨b3, memo3, hr3, hM3, hF3, hres3⟩ := ih mb mc a memo2 (f - 1) _ rc hS2 hM2 hb3 h3
    rw [hres1, hres2, hres3, j1_ite, ite_and3] at hW
    obtain ⟨rfl, hM4, hF4⟩ := crfT_callW hp hM3 hh rfl hW
    refine ⟨b1 && b2 && b3, memo3.insert (decE h) (b1 && b2 && b3), ?_, hM4,
      ((hF1.trans hF2).trans hF3).trans hF4, rfl⟩
    rw [← hd1, ← hd2, ← hd3]
    simp only [hmiss, StateT.run_bind, hr1, hr2, hr3, except_ok_bind]
    cases b1 <;> cases b2 <;> rfl
  | proj sn i e =>
    obtain ⟨hg, hb1, hd1, -, hb3, hd3⟩ := hR
    rw [L.getD_one] at hb1 hd1
    rw [L.getD_three] at hb3 hd3
    rw [ite_eq_right (by rw [hg]; decide)] at hW
    rcases hfd : callW p n "crm_find" [h, 0] m with _ | ⟨rf, mf⟩
      <;> simp only [hfd, reduceCtorEq, bW_none, bW_some] at hW
    obtain ⟨hmf, hne', rfl⟩ := callW_memoFind hp.find hfd; subst mf
    by_cases hhit : (mfindG crSch m h 0).headD 0 ≠ 0
    · rw [ite_eq_left hhit, Option.some.injEq, Prod.mk.injEq] at hW
      obtain ⟨rfl, rfl⟩ := hW
      obtain ⟨bv, hbv, hw⟩ := memoRV_hit crSch bmKey CrV m memo hM h 0 hne' hhit ⟨hh, rfl⟩
      refine ⟨bv, memo, ?_, hM, MemFrame.refl _ _ _, hw⟩
      change memo[decE h]? = some bv at hbv
      simp only [hbv]; rfl
    rw [ite_eq_right hhit] at hW
    have hmiss : memo[decE h]? = none :=
      memoRV_miss crSch bmKey CrV m memo hM h 0 ⟨hh, rfl⟩ hne' (by simpa using hhit)
    rw [ite_eq_right (by rw [hg]; decide), ite_eq_right (by rw [hg]; decide),
      ite_eq_right (by rw [hg]; decide)] at hW
    rcases h1 : callW p n "crf_go" [vis, f - 1, (eViewW m h).tail.tail.tail.headD 0] m with _ | ⟨ra, ma⟩
      <;> simp only [h1, reduceCtorEq, bW_none, bW_some] at hW
    obtain ⟨b1, memo1, hr1, hM1, hF1, hres1⟩ := ih m ma a memo (f - 1) _ ra hS hM hb3 h1
    have hS1 := (StageR.crf hS hF1).1
    rcases h2 : callW p n "env_find" [(eViewW m h).tail.headD 0, vis] ma with _ | ⟨re, me⟩
      <;> simp only [h2, reduceCtorEq, bW_none, bW_some] at hW
    obtain ⟨rfl, hval⟩ := envFind_callW hp hS1.check.env hb1 h2
    rw [hval, hres1, j1_ite, ite_and] at hW
    obtain ⟨rfl, hM2, hF2⟩ := crfT_callW hp hM1 hh rfl hW
    refine ⟨(fe.find? (decI ((eViewW m h).tail.headD 0))).isSome && b1,
      memo1.insert (decE h) ((fe.find? (decI ((eViewW m h).tail.headD 0))).isSome && b1), ?_, hM2,
      hF1.trans hF2, rfl⟩
    rw [← hd1, ← hd3]
    simp only [hmiss, StateT.run_bind, hr1, except_ok_bind]; rfl

/-- **The model of `crf_go` refines `constsResolveFGo`** at every L fuel: from a memory in the
stage relation with the memo table related to the twin's threaded memo, a returning call is the
twin's walk at the counter's fuel, reading only, answering the word, the memo related after. -/
@[refines ConRon.Arena.constsResolveFGo]
theorem crf_refines (n : Nat) : CrfOK p dn vis fe n := by
  induction n with
  | zero => intro m m' a memo f h r _ _ _ hc; rw [callW_zero] at hc; cases hc
  | succ n ih => exact crf_step hp n ih

/-- A memory whose walk-memo table `CRM` is related to some memo (its stamps are not ahead of
the epoch): what the entry's clear turns into the empty memo. -/
def CrOK (m : Mem) : Prop := ∃ memo, CrR m memo

/-- **`consts_resolve_ffast(vis, e)` refines `constsResolveFFast fe e`** under the stage relation
(with a related walk-memo table), in the `RefAM` shape of `IndStubs.lean`'s
`constsResolveFFast_spec`; the memo table stays related after. -/
theorem constsResolveFFast_ref (e : Word) (he : H e) :
    CallRef p "consts_resolve_ffast" [vis, e] (fun m a => StageR vis fe m a ∧ CrOK m)
      (constsResolveFFast fe (decI e))
      (fun m m' a r x => KeepPost vis fe decW0B m m' a r x ∧ CrOK m') := by
  refine CallRef.of_succ fun k m a r m' ⟨hS, memo0, hM0⟩ hc => ?_
  have hW := callW_model (M := fun mm => crffW p k mm vis e) (crff_spec p hp k · vis e) hc
  unfold crffW at hW
  cases h1 : callW p k "crm_clear" [] m with
  | none => rw [h1] at hW; cases hW
  | some q =>
  obtain ⟨rc, mc⟩ := q
  rw [h1, bW_some] at hW
  obtain ⟨s', hmc, -, hw, hclr⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (memoClearG_spec crSch p "crm_clear" hp.clear k _) h1
  simp only at hw hclr
  subst hmc
  rw [hclr] at hW
  cases h2 : callW p k "crf_go" [vis, 4000000000, e] (mclearG crSch m) with
  | none => rw [h2] at hW; cases hW
  | some q =>
  obtain ⟨rg, mg⟩ := q
  rw [h2, bW_some, Option.some.injEq, Prod.mk.injEq] at hW
  obtain ⟨rfl, rfl⟩ := hW
  have hfc : CrFrame m (mclearG crSch m) :=
    (mclearG_frame crSch m).mono (by simp) (by simp)
  have hSc := (StageR.crf hS hfc).1
  have hMc : CrR (mclearG crSch m) ∅ := memoRV_clear crSch crSch_wf bmKey CrV m memo0 hM0 hw
  obtain ⟨b, memo', hr, hM', hF, hres⟩ := crf_refines (dn := fun _ => none) hp k _ _ a ∅ _ e rg hSc hMc he h2
  rw [coreWalkFuel_toNat] at hr
  obtain ⟨hS', hG⟩ := StageR.crf hS (hfc.trans hF)
  refine ⟨b, a, ?_, ⟨hS', hG, ?_, ?_⟩, memo', hM'⟩
  · simp only [constsResolveFFast, StateT.run_bind, ← decE_eq, hr, except_ok_bind]; rfl
  · simp only [List.headD_cons, hres]; cases b <;> rfl
  · simp only [List.headD_cons, hres]; cases b <;> decide

/-- **`consts_resolve_ffast(vis, e)` refines `constsResolveFFast fe e`**, as a Hoare triple
(`RefAM`): the census link. -/
@[refines ConRon.Arena.constsResolveFFast]
theorem constsResolveFFast_refines (e : Word) (he : H e) :
    RefAM p "consts_resolve_ffast" [vis, e] (fun m a => StageR vis fe m a ∧ CrOK m)
      (constsResolveFFast fe (decI e))
      (fun m m' a r x => KeepPost vis fe decW0B m m' a r x ∧ CrOK m') :=
  (constsResolveFFast_ref hp e he).refAM

end rel

end L.Stubs
