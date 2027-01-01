module

public import ConAgua.Arena.WhnfDeltaRefine2
public import ConAgua.Arena.WhnfIota
import ConAgua.Arena.WhnfIotaRefine
import ConAgua.Arena.LdRd
import ConAgua.Arena.Inst1Refine
import ConAgua.Arena.SimLib
import ConAgua.Arena.WhnfCoreRefine
import ConAgua.Arena.RecLayout.CIDec
import ConAgua.Arena.PropReadLoops
public import ConAgua.Arena.PropRead
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import Std.Tactic.BVDecide.Normalize.BitVec
public import Std.Tactic.BVDecide.Normalize.Prop
import Std.WP.Tactic
import Std.WP.Triple.SpecLemmas
import all ConAgua.Arena.WhnfDelta
import all ConAgua.Arena.Store

@[expose] public section

/-!
# A definition's unfolding with its β steps: `lams_upto`, `const_body_at`, `head_beta`, `unfold_defn_body`

The twin's `unfoldDefinition` (con-ron task #230, con-leche task #703) takes the β steps at the
value's leading λs in one substitution: at `m` arguments and `j = min k m` of the value's `k` leading
λs, the body under `j` λs at the levels (`constBodyAt`, memoized by `(name, levels, j)`) with the
first `j` arguments substituted, applied to the others. Without a β step the value is applied to the
spine as before and β-reduced at its head where the value is itself a redex (`headRedex`).

The L functions (`WhnfDelta.lean`) are the twin's at `opn = false`, the only value outside the loops:
`prefixOpen false` is `false`, `headRedex false v r` is `headBeta r` at an application `v`.
Proved here, over the callees' refinements: `lamsUpto`, `constBodyAt` (the memo `cbSch`, array 107),
`headBeta`, `unfoldDefinitionAt`, and from them `unfoldDefinition` (`unfoldDefinition_refines'`).
-/

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Arena
set_option experimental.vcgen true

/-! ## `lams_upto(k, e)` -/

/-- **`lams_upto`'s model `luW`** (generated): its loop `luW.loop1`. -/
l_model lamsUpto_spec (p : Prog) (hp : p.lookup "lams_upto" = some lamsUptoL)
  fns [hp ↦ luW list]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rd_spec, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  finish [tierW, idxW]

/-- **The `lams_upto` loop refines `lamsUpto`**, by induction on the count left (`k - i`):
read-only, the answer counted from `i`. -/
theorem luW_ok (m : Mem) (a : AState) (hR : ArenaR m a) :
    ∀ (K n : Nat) (k e i : Word) (r : List Word) (m' : Mem), k.toNat - i.toNat = K → i ≤ k → HW e →
      luW.loop1 n m k e i = some (r, m') →
      m' = m ∧ (lamsUpto K (decE e)).run a = .ok ((r.headD 0).toNat - i.toNat, a) ∧
        i ≤ r.headD 0 ∧ r.headD 0 ≤ k := by
  intro K
  induction K with
  | zero =>
    intro n k e i r m' hK hik he h
    have hni : ¬ i < k := fun hl => by have : i.toNat < k.toNat := hl; omega
    cases n with
    | zero => simp [luW.loop1] at h
    | succ n =>
      rw [luW.loop1.arm3 n m k e i hni] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      have hki : k = i := UInt64.le_antisymm (UInt64.not_lt.mp hni) hik
      subst hki
      exact ⟨rfl, by simp [lamsUpto]; rfl, UInt64.le_refl _, UInt64.le_refl _⟩
  | succ K ih =>
    intro n k e i r m' hK hik he h
    have hlt : i < k := by have : i.toNat < k.toNat := by omega
                           exact this
    cases n with
    | zero => simp [luW.loop1] at h
    | succ n =>
    by_cases h5 : tagW e ≠ 5
    · rw [luW.loop1.arm1 n m k e i hlt h5] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      refine ⟨rfl, ?_, UInt64.le_refl _, UInt64.le_of_lt hlt⟩
      simp only [lamsUpto, decE_tag_lam_beq e he, h5, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, Nat.sub_self]; rfl
    have h5' : tagW e = 5 := by simpa using h5
    by_cases hv1 : tierW e ≠ 0 ∧ rdW (m.arr64 CTL) 1 = 0
    · rw [luW.loop1.abort1 n m k e i hlt h5' hv1] at h; cases h
    by_cases hv2 : tcnt m LAM (tierW e) ≤ idxW e
    · rw [luW.loop1.abort2 n m k e i hlt h5' hv1 hv2] at h; cases h
    rw [luW.loop1.arm2 n m k e i hlt h5' hv1 hv2] at h
    have hvb := viewBind_lam m a hR e he ⟨hv1, UInt64.not_le.mp hv2⟩ h5'
    have hb := (view_lam m a hR e he ⟨hv1, UInt64.not_le.mp hv2⟩ h5').2.2
    have hi1 := uint64_succ_toNat k i hlt
    obtain ⟨hm, hrun, hlo, hhi⟩ := ih n k _ (i + 1) r m' (by omega)
      (by rw [UInt64.le_iff_toNat_le, hi1]; have : i.toNat < k.toNat := hlt; omega) hb h
    have hlo' : (i + 1).toNat ≤ (r.headD 0).toNat := hlo
    refine ⟨hm, ?_, UInt64.le_iff_toNat_le.mpr (by omega), hhi⟩
    simp only [lamsUpto, decE_tag_lam_beq e he, h5', decide_true, ↓reduceIte, StateT.run_bind,
      viewBind_run, hvb, except_ok_bind, hrun]
    have e1 : (r.headD 0).toNat - (i + 1).toNat + 1 = (r.headD 0).toNat - i.toNat := by
      rw [hi1]; omega
    rw [← e1]; rfl

/-- **`lams_upto` as a run**: the memory and the state unchanged, the answer at most `k`. -/
theorem callW_lamsUpto (p : Prog) (hp : p.lookup "lams_upto" = some lamsUptoL) (n : Nat) (m : Mem)
    (a : AState) (hR : ArenaR m a) (k e : Word) (he : HW e) (r : List Word) (m' : Mem)
    (h : callW p n "lams_upto" [k, e] m = some (r, m')) :
    m' = m ∧ (lamsUpto k.toNat (decE e)).run a = .ok ((r.headD 0).toNat, a) ∧ r.headD 0 ≤ k := by
  obtain ⟨t, ht, -, hW⟩ := triple_of_callW (lamsUpto_spec p hp n ⟨m, Locals.init []⟩ k e) h
  rw [ht] at hW
  cases n with
  | zero => simp [luW] at hW
  | succ n =>
    simp only [luW] at hW
    obtain ⟨hm, hrun, -, hhi⟩ := luW_ok m a hR k.toNat (n + 1) k e 0 r m' (by simp)
      (UInt64.le_iff_toNat_le.mpr (by simp)) he hW
    simp only [UInt64.toNat_zero, Nat.sub_zero] at hrun
    exact ⟨hm, hrun, hhi⟩

/-! ## `const_body_at(n, po, pl, value, us, j)`: the memo `cbSch` -/

/-- `cbKey`'s second word for a level list and a β count. -/
theorem cbKey_dk (n u j : Word) (hu : HW u) (hj : HW j) :
    cbKey.dk n (u ||| (j <<< 32)) = ((decI n : NIdx), (decI u : LsIdx), j.toNat) := by
  simp only [cbKey]
  rw [show u ||| (j <<< 32) = genW u j from rfl, genW_lo u j hu, genW_hi u j hu hj]

/-- A probe of `constBodyC`. -/
theorem memoRV_findB {S : MemoSch} {m : Mem} {t : Std.HashMap (NIdx × LsIdx × Nat) EIdx}
    (h : MemoRV S cbKey VH m t) (x y : Word) (hx : x.toNat < 2 ^ 32)
    (hr : mfindG S m x y ≠ []) :
    ((mfindG S m x y).headD 0 ≠ 0 →
      t[cbKey.dk x y]? = some (decE (mvG S m ((mfindG S m x y).tail.headD 0))) ∧
      (mvG S m ((mfindG S m x y).tail.headD 0)).toNat < 2 ^ 32) ∧
    ((mfindG S m x y).headD 0 = 0 → t[cbKey.dk x y]? = none) := by
  refine ⟨fun hh => ?_, fun hh => memoRV_miss S cbKey VH m t h x y hx hr hh⟩
  obtain ⟨v, h1, h2, h3⟩ := memoRV_hit S cbKey VH m t h x y hr hh hx
  exact ⟨h1.trans (congrArg some h2), h3⟩

/-- **`constBodyC`'s `find; put`**. -/
theorem CoreRM.setCb {m m' : Mem} {c : Caches} {M : ModeMaps} {eb : Word} (h : CoreRM m c M eb)
    (k1 k2 w : Word) (hk : k1.toNat < 2 ^ 32) (hw : HW w)
    (hs : msetG cbSch m k1 k2 w = some m') :
    CoreRM m' { c with constBodyC := c.constBodyC.insert (cbKey.dk k1 k2) (decE w) } M eb := by
  have hf := msetG_frame cbSch (coreSch_wf _ _ (by decide) (by decide)) m m' k1 k2 w hs
  have wf := coreSch_wf
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.eb1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.wc.frame (wf _ _ (by decide) (by decide)) vh_const (by decide) (by decide) hf
  · exact h.wk.frame (wf _ _ (by decide) (by decide)) vh_const (by decide) (by decide) hf
  · exact h.wh.frame (wf _ _ (by decide) (by decide)) vh_const (by decide) (by decide) hf
  · exact h.inf.frame (wf _ _ (by decide) (by decide)) vh_const (by decide) (by decide) hf
  · exact h.io.frame (wf _ _ (by decide) (by decide)) vh_const (by decide) (by decide) hf
  · exact h.de.frame (wf _ _ (by decide) (by decide)) vb_const (by decide) (by decide) hf
  · exact memoRV_frame _ (wf _ _ (by decide) (by decide)) _ _ [cbSch.arr] [cbSch.cs + 1]
      (by decide) (by decide) m m' hf (vh_const m m') _ h.ct
  · exact memoRV_frame _ (wf _ _ (by decide) (by decide)) _ _ [cbSch.arr] [cbSch.cs + 1]
      (by decide) (by decide) m m' hf (vh_const m m') _ h.cv
  · exact memoRV_frame _ (wf _ _ (by decide) (by decide)) _ _ [cbSch.arr] [cbSch.cs + 1]
      (by decide) (by decide) m m' hf (vh_const m m') _ h.rr
  · exact memoRG_frame _ (wf _ _ (by decide) (by decide)) _ _ [cbSch.arr] [cbSch.cs + 1]
      (by decide) (by decide) m m' hf _ h.lq
  · exact memoRG_frame _ (wf _ _ (by decide) (by decide)) _ _ [cbSch.arr] [cbSch.cs + 1]
      (by decide) (by decide) m m' hf _ h.lsq
  · exact memoRV_set cbSch (coreSch_wf _ _ (by decide) (by decide)) cbKey VH
      (fun _ _ _ _ _ h => h) m c.constBodyC h.cb k1 k2 w hk (decE w) ⟨rfl, hw⟩ m' hs

/-- **`const_body_at`'s model `cbaW`** (generated), `lam_body` and `inst_lp` through their runs. -/
l_model constBodyAt_spec (p : Prog) (hp : WhnfDeltaProg p)
  fns [hp.constBodyAt ↦ cbaW]
  specs [memoFindG_spec cbSch p _ hp.cbFind n, memoPutG_spec cbSch p _ hp.cbPut n,
    callW_spec p n "lam_body", callW_spec p n "inst_lp"]
  grind [arena_grind] finish [mvG]

theorem constBodyAt_run_hit (n : NIdx) (lps : List NIdx) (value : EIdx) (us : LsIdx) (j : Nat)
    (a : AState) (r : EIdx) (h : a.caches.constBodyC[(n, us, j)]? = some r) :
    (constBodyAt n lps value us j).run a = .ok (r, a) := by
  simp [constBodyAt, h, StateT.run_bind, StateT.run_get]; rfl

theorem constBodyAt_run_miss (n : NIdx) (lps : List NIdx) (value : EIdx) (us : LsIdx) (j : Nat)
    (a a₁ : AState) (b r : EIdx) (h : a.caches.constBodyC[(n, us, j)]? = none)
    (hb : (lamBody j value).run a = .ok (b, a))
    (hi : (instLPFast coreWalkFuel lps us b).run a = .ok (r, a₁)) :
    (constBodyAt n lps value us j).run a = .ok (r, { a₁ with caches := { a₁.caches with
      constBodyC := a₁.caches.constBodyC.insert (n, us, j) r } }) := by
  simp [constBodyAt, h, StateT.run_bind, StateT.run_get, hb, except_ok_bind, hi]
  rfl

section cba
variable (p : Prog)

/-- **`const_body_at` refines `constBodyAt`** (`inst_lp` as the hypothesis `InstLPOK`). -/
theorem callW_constBodyAt (hp : WhnfDeltaProg p) (hlb : p.lookup "lam_body" = some lamBodyL)
    (hlp : InstLPOK p) (n : Nat) (s₀ : St) (a₀ : AState) (dn : NIdx → Option ConLeche.Name)
    (vis : Word) (fe : IFEnv) (MM : ModeMaps) (eb nm po pl value us j : Word) (lps : List NIdx)
    (hS : CoreS dn s₀.mem a₀ vis fe MM eb) (hnm : HW nm) (hv : HW value) (hus : HW us)
    (hlps : hslice? (erecP s₀.mem) po.toNat pl.toNat = some lps) (r : List Word) (m' : Mem)
    (hc : callW p n "const_body_at" [nm, po, pl, value, us, j] s₀.mem = some (r, m')) :
    CoreRef (constBodyAt (decI nm) lps (decE value) (decI us) j.toNat) a₀ decH dn s₀.mem vis fe MM eb
      r m' ResH := by
  cases n with
  | zero => rw [callW_zero] at hc; cases hc
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (constBodyAt_spec p hp (n + 1) s₀ nm po pl value us j) hc
  rw [cbaW.eq_2] at hW
  by_cases hj : j >>> 32 ≠ 0
  · rw [ite_eq_left hj] at hW; cases hW
  rw [ite_eq_right hj] at hW
  have hjw : HW j := by
    have h0 : j >>> 32 = 0 := by simpa using hj
    unfold HW
    have := congrArg UInt64.toNat h0
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow] at this
    simp at this; omega
  have hdk := cbKey_dk nm us j hus hjw
  obtain ⟨h0, hW⟩ := of_ite_none hW
  have hf := memoRV_findB hS.core.cb nm (us ||| (j <<< 32)) hnm h0
  rw [hdk] at hf
  by_cases h1 : (mfindG cbSch s₀.mem nm (us ||| (j <<< 32))).headD 0 ≠ 0
  · rw [ite_eq_left h1] at hW
    obtain ⟨hr, hm⟩ := Prod.mk.inj (Option.some.inj hW)
    obtain ⟨hv', hv32⟩ := hf.1 h1
    have hrun1 := constBodyAt_run_hit (decI nm) lps (decE value) (decI us) j.toNat a₀ _ hv'
    refine CoreRef.of_pure hS hrun1 hm.symm ?_ ?_
    · simp only [decH]; rw [← hr]; rfl
    · unfold ResH HW; rw [← hr]; exact hv32
  rw [ite_eq_right h1] at hW
  have hmiss := hf.2 (by simpa using h1)
  rcases hc0 : callW p n "lam_body" [j, value] s₀.mem with _ | ⟨rb, mb⟩ <;>
    simp only [hc0, cbaW.k_lam_body.none, cbaW.k_lam_body.eq_2, reduceCtorEq] at hW
  obtain ⟨hmb, hrunb, hwb⟩ := callW_lamBody p hlb n s₀.mem a₀ hS.arena.base _ value hv rb mb hc0
  subst hmb
  rcases hci : callW p n "inst_lp" [po, pl, us, rb.headD 0] s₀.mem with _ | ⟨r₁, m₁⟩ <;>
    simp only [hci, cbaW.k_inst_lp.none, cbaW.k_inst_lp.eq_2, reduceCtorEq] at hW
  obtain ⟨hok, ⟨M', hS₁, hK, hSt⟩, hres, hr₁⟩ :=
    CoreSpec.of_callW (hlp n s₀ a₀ dn vis fe MM eb po pl us (rb.headD 0) lps hS hwb hus hlps) hci
  have hrunI := AM.run_of_ok _ _ hok
  rw [hres] at hrunI
  have hrun2 := constBodyAt_run_miss (decI nm) lps (decE value) (decI us) j.toNat a₀ _ _ _ hmiss
    hrunb hrunI
  simp only [decH] at hrun2
  obtain ⟨h2, hW⟩ := of_ite_none hW
  cases hpu : mputG cbSch m₁ nm (us ||| (j <<< 32)) (r₁.headD 0)
      ((mfindG cbSch m₁ nm (us ||| (j <<< 32))).headD 0)
      ((mfindG cbSch m₁ nm (us ||| (j <<< 32))).tail.headD 0) with
  | none => rw [hpu, cbaW.k_cb_put.none] at hW; cases hW
  | some m₂ =>
  rw [hpu, cbaW.k_cb_put.arm1] at hW
  obtain ⟨hr, hm⟩ := Prod.mk.inj (Option.some.inj hW)
  have hs : msetG cbSch m₁ nm (us ||| (j <<< 32)) (r₁.headD 0) = some m₂ := by
    rw [msetG_eq _ _ _ _ _ h2]; exact hpu
  have hwv : HW (r₁.headD 0) := hr₁
  have hcore := hS₁.core.setCb nm (us ||| (j <<< 32)) (r₁.headD 0) hnm hwv hs
  rw [hdk] at hcore
  obtain ⟨hS₂, hSt₂⟩ := CoreS.setMemo cbSch _ hS₁
    (msetG_frame cbSch (coreSch_wf _ _ (by decide) (by decide)) _ _ _ _ _ hs)
    (by decide) (by decide) (by decide) (by decide) hcore rfl rfl
  refine CoreRef.of_run hrun2 (hm ▸ ⟨M', hS₂, hK, hSt.trans hSt₂⟩) ?_ ?_
  · simp only [decH]; rw [← hr]
  · unfold ResH HW; rw [← hr]; exact hwv

end cba

/-! ## `head_beta(e)`, `unfold_defn_body(e, n, po, pl, value, us)`, `unfold_defn_at(e, n, us, p)`: the models -/

/-- **`head_beta`'s model `hbW`** (generated). -/
l_model headBeta_spec (p : Prog) (hp : WhnfDeltaProg p)
  fns [hp.headBeta ↦ hbW]
  specs [callW_spec p n "get_app_fn", callW_spec p n "get_app_args", callW_spec p n "lams_upto",
    callW_spec p n "lam_body", callW_spec p n "inst_list", callW_spec p n "mk_app_n_from"]
  grind [arena_grind]

/-- **`unfold_defn_body`'s model `udbW`** (generated). -/
l_model unfoldDefnBody_spec (p : Prog) (hp : WhnfDeltaProg p)
  fns [hp.unfoldDefnBody ↦ udbW tuple]
  specs [callW_spec p n "app_count_at", callW_spec p n "lams_upto", callW_spec p n "const_val_at",
    callW_spec p n "get_app_args", callW_spec p n "mk_app_n", callW_spec p n "head_beta",
    callW_spec p n "const_body_at", callW_spec p n "inst_list", callW_spec p n "mk_app_n_from"]
  grind [arena_grind] fold [tierW, idxW]
  extra [evalE_tagE]
  finish [tierW, idxW]

/-- **`unfold_defn_at`'s model `udaW`** (generated). -/
l_model unfoldDefnAt_spec (p : Prog) (hp : WhnfDeltaProg p)
  fns [hp.unfoldDefnAt ↦ udaW tuple]
  specs [callW_spec p n "unfold_defn_body"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rd_spec, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE, ld64_rdT_spec]
  finish [tierW, idxW, erRd] gen 30


/-! ## The twin's side: the spine ranges and the runs -/

/-- `mkAppRange` up to `hi` is `mkAppNFrom` on the arguments below `hi`. -/
theorem mkAppRange_eq (args : Array EIdx) (hi : Nat) (hhi : hi ≤ args.size) :
    ∀ (K : Nat) (f : EIdx) (i : Nat), hi - i = K →
      mkAppRange f args i hi = mkAppNFrom f (args.extract 0 hi) i := by
  intro K
  induction K with
  | zero =>
    intro f i hK
    have h1 : ¬ (i < hi ∧ i < args.size) := by omega
    have h2 : ¬ i < (args.extract 0 hi).size := by simp; omega
    rw [mkAppRange, mkAppNFrom, dite_eq_right h1, dite_eq_right h2]
  | succ K ih =>
    intro f i hK
    have h1 : i < hi ∧ i < args.size := by omega
    have h2 : i < (args.extract 0 hi).size := by simp; omega
    rw [mkAppRange, mkAppNFrom, dite_eq_left h1, dite_eq_left h2]
    simp only [Array.getElem_extract, Nat.zero_add]
    congr 1; funext g; exact ih g (i + 1) (by omega)

/-- `mkAppRange` to the end is `mkAppNFrom`. -/
theorem mkAppRange_size (f : EIdx) (args : Array EIdx) (i : Nat) :
    mkAppRange f args i args.size = mkAppNFrom f args i := by
  rw [mkAppRange_eq args args.size (Nat.le_refl _) _ f i rfl, Array.extract_size]

/-- A prefix of a stack slice. -/
theorem SpineR.extract {m : Mem} {off cnt : Word} {xs : Array EIdx} (h : SpineR m off cnt xs)
    (k : Word) (hk : k ≤ cnt) : SpineR m off k (xs.extract 0 k.toNat) := by
  have hk' : k.toNat ≤ cnt.toNat := hk
  have hs := h.size
  refine ⟨by simp; omega, by have := h.bound; omega, fun i hi => h.lt i (by omega), fun i hi => ?_⟩
  simp only [Array.getElem_extract, Nat.zero_add]
  exact h.get i (by simp at hi; omega)

theorem headBeta_run_zero {a : AState} {e v : EIdx} {args : List EIdx}
    (hgf : (getAppFn coreWalkFuel e).run a = .ok (v, a))
    (hga : (getAppArgs coreWalkFuel e).run a = .ok (args, a))
    (hlu : (lamsUpto args.toArray.size v).run a = .ok (0, a)) :
    (headBeta e).run a = .ok (e, a) := by
  simp only [headBeta, StateT.run_bind, hgf, hga, hlu, except_ok_bind, ↓reduceIte]; rfl

theorem headBeta_run_beta {a a₁ a₂ : AState} {e v b r r₂ : EIdx} {args : List EIdx} {j : Nat}
    (hgf : (getAppFn coreWalkFuel e).run a = .ok (v, a))
    (hga : (getAppArgs coreWalkFuel e).run a = .ok (args, a))
    (hlu : (lamsUpto args.toArray.size v).run a = .ok (j, a)) (hj : j ≠ 0)
    (hlb : (lamBody j v).run a = .ok (b, a))
    (hir : (instantiateRevRange coreWalkFuel b args.toArray 0 (clampTo j args.toArray.size) 0).run a =
      .ok (r, a₁))
    (hmk : (mkAppNFrom r args.toArray (clampTo j args.toArray.size)).run a₁ = .ok (r₂, a₂)) :
    (headBeta e).run a = .ok (r₂, a₂) := by
  simp only [headBeta, StateT.run_bind, hgf, hga, hlu, except_ok_bind, hj, ↓reduceIte, hlb, hir,
    mkAppRange_size, hmk]

section hb
variable (p : Prog)

/-- **`head_beta` refines `headBeta`.** -/
theorem callW_headBeta (hp : WhnfDeltaProg' p) (hlb : p.lookup "lam_body" = some lamBodyL)
    (hir : InstRangeOK p) (n : Nat) (s₀ : St) (a₀ : AState) (dn : NIdx → Option ConLeche.Name)
    (vis : Word) (fe : IFEnv) (MM : ModeMaps) (eb e : Word) (hC : CoreS dn s₀.mem a₀ vis fe MM eb)
    (he : HW e) (r : List Word) (m' : Mem) (h : callW p n "head_beta" [e] s₀.mem = some (r, m')) :
    CoreRef (headBeta (decE e)) a₀ decH dn s₀.mem vis fe MM eb r m' ResH := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (headBeta_spec p hp.toWhnfDeltaProg (n + 1) s₀ e) h
  rw [hbW.arm1] at hW
  -- get_app_fn
  rcases h1 : callW p n "get_app_fn" [e] s₀.mem with _ | ⟨r₁, m₁⟩ <;>
    simp only [h1, hbW.k_get_app_fn.none, hbW.k_get_app_fn.arm1, reduceCtorEq] at hW
  obtain ⟨t₁, ht₁, hm₁, -, hhw1, hgf⟩ := triple_of_callW
    (getAppFn_refines p hp.spine n s₀ a₀ hC.arena.base e he) h1
  have hm1 : m₁ = s₀.mem := by rw [← ht₁, hm₁]
  subst hm1
  -- get_app_args
  rcases h2 : callW p n "get_app_args" [e] s₀.mem with _ | ⟨r₂, m₂⟩ <;>
    simp only [h2, hbW.k_get_app_args.none, hbW.k_get_app_args.arm1, reduceCtorEq] at hW
  obtain ⟨t₂, ht₂, -, hfr₂, hgrew, hao, htop2, xs, hxrun, hsp⟩ := triple_of_callW
    (getAppArgs_refines p hp.spine n ⟨s₀.mem, Locals.init []⟩ _ hC.arena.base e he hC.spn) h2
  subst ht₂
  have hS₂ : CoreS dn t₂.mem a₀ vis fe MM eb :=
    hC.frame_stk hfr₂ (fun b hb => by simpa using hb) (fun x hx => by simpa using hx)
  have hsz : xs.toArray.size = (r₂.tail.headD 0).toNat := hsp.size
  have hlo : (r₂.headD 0).toNat + (r₂.tail.headD 0).toNat ≤ (spTop t₂.mem).toNat := by
    have hb := hsp.bound
    have hspn := hS₂.spn
    rw [htop2, ← hao]
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; exact Nat.le_refl _
  -- lams_upto
  rcases h3 : callW p n "lams_upto" [r₂.tail.headD 0, r₁.headD 0] t₂.mem with _ | ⟨r₃, m₃⟩ <;>
    simp only [h3, hbW.k_lams_upto.none, reduceCtorEq] at hW
  obtain ⟨hm3, hlu, hjle⟩ := callW_lamsUpto p hp.lamsUpto n t₂.mem a₀ hS₂.arena.base _ _ hhw1 r₃ m₃ h3
  subst hm3
  rw [← hsz] at hlu
  by_cases hj0 : r₃.headD 0 = 0
  · rw [hbW.k_lams_upto.arm1 p n _ _ _ _ _ _ _ hj0] at hW
    obtain ⟨hr, hm⟩ := Prod.mk.inj (Option.some.inj hW)
    rw [hj0] at hlu
    have hrun := headBeta_run_zero hgf hxrun hlu
    have hfr6 : MemFrame [SPN] [136] t₂.mem (t₂.mem.set64 CTL 136 (rdW (s₀.mem.arr64 CTL) 136)) :=
      (MemFrame.setCtl t₂.mem 136 _).mono (by simp) (by simp)
    refine CoreRef.of_run hrun ⟨MM, hm ▸ hS₂.frame_stk hfr6 (fun b hb => by simpa using hb)
      (fun x hx => by simpa using hx), KeptAll.refl _ _, hm ▸ StackKept.restoreG' hgrew⟩ ?_ ?_
    · simp only [decH]; rw [← hr]
    · unfold ResH; rw [← hr]; exact he
  -- the β steps
  have hq : ∃ q : Word, (if r₃.headD 0 < r₂.tail.headD 0 then hbW.j1 p n (r₁.headD 0)
      (rdW (s₀.mem.arr64 CTL) 136) (r₂.headD 0) (r₂.tail.headD 0) (r₃.headD 0) (r₃.headD 0) t₂.mem
      else hbW.j1 p n (r₁.headD 0) (rdW (s₀.mem.arr64 CTL) 136) (r₂.headD 0) (r₂.tail.headD 0)
        (r₃.headD 0) (r₂.tail.headD 0) t₂.mem) =
      hbW.j1 p n (r₁.headD 0) (rdW (s₀.mem.arr64 CTL) 136) (r₂.headD 0) (r₂.tail.headD 0)
        (r₃.headD 0) q t₂.mem ∧ q.toNat = clampTo (r₃.headD 0).toNat xs.toArray.size ∧
        q ≤ r₂.tail.headD 0 := by
    by_cases hlt : r₃.headD 0 < r₂.tail.headD 0
    · refine ⟨r₃.headD 0, by simp only [hlt, ↓reduceIte], ?_, UInt64.le_of_lt hlt⟩
      have : (r₃.headD 0).toNat < (r₂.tail.headD 0).toNat := hlt
      simp only [clampTo, hsz, this, ↓reduceIte]
    · refine ⟨r₂.tail.headD 0, by simp only [hlt, ↓reduceIte], ?_, UInt64.le_refl _⟩
      have : ¬ (r₃.headD 0).toNat < (r₂.tail.headD 0).toNat := hlt
      simp only [clampTo, hsz, this, ↓reduceIte]
  obtain ⟨q, hqe, hqn, hqle⟩ := hq
  have hW' : hbW.j1 p n (r₁.headD 0) (rdW (s₀.mem.arr64 CTL) 136) (r₂.headD 0) (r₂.tail.headD 0)
      (r₃.headD 0) q t₂.mem = some (r.headD 0, s'.mem) := by
    rw [← hqe]
    by_cases hlt : r₃.headD 0 < r₂.tail.headD 0
    · simp only [hlt, ↓reduceIte]; rwa [hbW.k_lams_upto.arm2 p n _ _ _ _ _ _ _ hj0 hlt] at hW
    · simp only [hlt, ↓reduceIte]; rwa [hbW.k_lams_upto.arm3 p n _ _ _ _ _ _ _ hj0 hlt] at hW
  clear hW hqe
  rw [hbW.j1.arm1] at hW'
  -- lam_body
  rcases h4 : callW p n "lam_body" [r₃.headD 0, r₁.headD 0] t₂.mem with _ | ⟨r₄, m₄⟩ <;>
    simp only [h4, hbW.k_lam_body.none, hbW.k_lam_body.arm1, reduceCtorEq] at hW'
  obtain ⟨hm4, hrunb, hwb⟩ := callW_lamBody p hlb n t₂.mem a₀ hS₂.arena.base _ _ hhw1 r₄ m₄ h4
  subst hm4
  -- inst_list
  rcases h5 : callW p n "inst_list" [r₄.headD 0, r₂.headD 0, q, 0] t₂.mem with _ | ⟨r₅, m₅⟩ <;>
    simp only [h5, hbW.k_inst_list.none, hbW.k_inst_list.arm1, reduceCtorEq] at hW'
  have h5' : callW p n "inst_list" [r₄.headD 0, r₂.headD 0 + 0, q - 0, 0] t₂.mem = some (r₅, m₅) := by
    simpa using h5
  obtain ⟨hok5, ⟨M5, hS5, hK5, hSt5⟩, hres5, hr5⟩ := bp_inst p hir n hS₂ hwb UInt64.zero_le hqle
    hsp hlo h5'
  rw [hqn] at hok5 hres5 hS5
  -- mk_app_n_from
  rcases h6 : callW p n "mk_app_n_from" [r₅.headD 0, r₂.headD 0, r₂.tail.headD 0, q] m₅ with _ | ⟨r₆, m₆⟩ <;>
    simp only [h6, hbW.k_mk_app_n_from.none, hbW.k_mk_app_n_from.arm1, reduceCtorEq] at hW'
  obtain ⟨hr, hm⟩ := Prod.mk.inj (Option.some.inj hW')
  have har5 : SpineR m₅ (r₂.headD 0) (r₂.tail.headD 0) xs.toArray :=
    hsp.keep hSt5.size hSt5.below hlo hS₂.spn
  obtain ⟨hok6, hD6, hres6, hfr6, hhw6⟩ := callW_mkAppNFrom p hp.spine n ⟨m₅, Locals.init []⟩ _
    hS5.arena (r₅.headD 0) (r₂.headD 0) (r₂.tail.headD 0) q xs.toArray hr5 har5 hqle r₆ m₆ h6
  rw [hqn] at hok6 hD6 hres6
  have hcpl := Keeps.run (keeps_cpl_mkAppNFrom (decE (r₅.headD 0)) xs.toArray
    (clampTo (r₃.headD 0).toNat xs.toArray.size)) (AM.run_of_ok _ _ hok6)
  have hS6 := hS5.of_app hD6 hcpl hfr6
  have hrun5 := AM.run_of_ok _ _ hok5
  rw [hres5] at hrun5
  have hrun6 := AM.run_of_ok _ _ hok6
  rw [hres6] at hrun6
  have hlu' : (lamsUpto xs.toArray.size (decE (r₁.headD 0))).run a₀ = .ok ((r₃.headD 0).toNat, a₀) := hlu
  have hj0' : (r₃.headD 0).toNat ≠ 0 := fun h0 => hj0 (UInt64.toNat_inj.mp (by simpa using h0))
  have hrun := headBeta_run_beta hgf hxrun hlu' hj0' hrunb (by simpa [decH] using hrun5) hrun6
  have hfr7 : MemFrame [SPN] [136] m₆ (m₆.set64 CTL 136 (rdW (s₀.mem.arr64 CTL) 136)) :=
    (MemFrame.setCtl m₆ 136 _).mono (by simp) (by simp)
  have hgrew7 : StackGrew s₀.mem m₆ :=
    hgrew.trans (hSt5.trans (StackKept.of_app_frame hfr6)).toGrew
  refine CoreRef.of_run hrun ⟨M5, hm ▸ hS6.frame_stk hfr7 (fun b hb => by simpa using hb)
    (fun x hx => by simpa using hx), hK5, hm ▸ StackKept.restoreG' hgrew7⟩ ?_ ?_
  · simp only [decH]; rw [← hr]
  · unfold ResH; rw [← hr]; exact hhw6

end hb
section refs14
variable (p : Prog)

/-- **`mk_app_n` as a run**: the twin's `mkAppN`, `ArenaD` after it, only the `app` tables written,
and the result a handle word. -/
theorem callW_mkAppN (hp : SpineProg p) (n : Nat) (s₀ : St) (a₀ : AState) (hD : ArenaD s₀.mem a₀)
    (f o k : Word) (xs : Array EIdx) (hf : HW f) (hx : SpineR s₀.mem o k xs) (r : List Word)
    (m' : Mem) (h : callW p n "mk_app_n" [f, o, k] s₀.mem = some (r, m')) :
    AM.ok (mkAppN (decE f) xs.toList) a₀ ∧ ArenaD m' (AM.st (mkAppN (decE f) xs.toList) a₀) ∧
    AM.res (mkAppN (decE f) xs.toList) a₀ = decE (r.headD 0) ∧
    MemFrame [AREC, ASLOT, ADER, tier1 AREC, tier1 ASLOT, tier1 ADER] [4, 5] s₀.mem m' ∧ HW (r.headD 0) := by
  obtain ⟨s', rfl, -, hok, hD', hres, hfr⟩ := triple_of_callW (Q := fun r s' =>
      LocEq s' s₀ ∧ AM.ok (mkAppN (decE f) xs.toList) a₀ ∧
        ArenaD s'.mem (AM.st (mkAppN (decE f) xs.toList) a₀) ∧
        AM.res (mkAppN (decE f) xs.toList) a₀ = decE (r.headD 0) ∧
        MemFrame [AREC, ASLOT, ADER, tier1 AREC, tier1 ASLOT, tier1 ADER] [4, 5] s₀.mem s'.mem)
    (mkAppN_refines p hp n s₀ a₀ hD f o k xs hf hx) h
  obtain ⟨s'', hm⟩ := triple_of_callW (mkAppNL_spec p hp.derb hp.appf hp.appp hp.appi hp.mkapp hp.mkn
    n s₀ f o k) h
  exact ⟨hok, hD', hres, hfr, mkAppNFromW_hw k.toNat s₀.mem a₀ f o k 0 (by simp) hD hf _ _ hm.2.2⟩

end refs14

/-! ## `unfold_defn_body`: the twin's `unfoldDefinitionAt false` -/

/-- **The callees of the unfolding outside `WhnfDeltaProg'`**: two lookups and the two walks the
proofs take as hypotheses (`inst_lp`, `inst_list` on a stack range). -/
structure UnfoldCallees (p : Prog) : Prop where
  lamBody : p.lookup "lam_body" = some lamBodyL
  appCountAt : p.lookup "app_count_at" = some appCountAtL
  instLP : InstLPOK p
  instRange : InstRangeOK p

theorem headRedex_false_app {v r : EIdx} (h : (v.tag == ETag.app) = true) :
    headRedex false v r = headBeta r := by
  simp [headRedex, h]

theorem headRedex_false_not {v r : EIdx} (h : (v.tag == ETag.app) = false) :
    headRedex false v r = pure r := by
  simp [headRedex, h]

theorem udAt_run_zero {a a₁ a₂ a₃ : AState} {e v r r₂ val : EIdx} {n : NIdx} {lps : List NIdx}
    {us : LsIdx} {m : Nat} {args : List EIdx}
    (hna : (numArgs coreWalkFuel e).run a = .ok (m, a))
    (hlu : (lamsUpto m val).run a = .ok (0, a))
    (hcv : (constValAt n lps val us).run a = .ok (v, a₁))
    (hga : (getAppArgs coreWalkFuel e).run a₁ = .ok (args, a₁))
    (hmk : (mkAppN v args).run a₁ = .ok (r, a₂))
    (hhr : (headRedex false v r).run a₂ = .ok (r₂, a₃)) :
    (unfoldDefinitionAt false e n lps val us).run a = .ok (some r₂, a₃) := by
  simp only [unfoldDefinitionAt, StateT.run_bind, hna, hlu, except_ok_bind, ↓reduceIte, hcv, hga,
    hmk, hhr]; rfl

theorem udAt_run_beta {a a₁ a₂ : AState} {e b r val : EIdx} {n : NIdx} {lps : List NIdx}
    {us : LsIdx} {m j : Nat} {args : List EIdx}
    (hna : (numArgs coreWalkFuel e).run a = .ok (m, a))
    (hlu : (lamsUpto m val).run a = .ok (j, a)) (hj : j ≠ 0)
    (hcb : (constBodyAt n lps val us j).run a = .ok (b, a₁))
    (hga : (getAppArgs coreWalkFuel e).run a₁ = .ok (args, a₁))
    (hir : (instantiateRevRange coreWalkFuel b args.toArray 0 (clampTo j args.toArray.size) 0).run a₁ =
      .ok (r, a₂)) :
    (unfoldDefinitionAt false e n lps val us).run a =
      if m = j then .ok (some r, a₂)
      else (do
        let r₂ ← mkAppRange r args.toArray (clampTo j args.toArray.size) (clampTo m args.toArray.size)
        pure (some r₂) : AM (Option EIdx)).run a₂ := by
  simp only [unfoldDefinitionAt, StateT.run_bind, hna, hlu, except_ok_bind, hj, ↓reduceIte,
    prefixOpen, pure_bind, Bool.false_eq_true, hcb, hga, hir]
  split <;> rfl

section udb
variable (p : Prog)

/-- **`unfold_defn_body` refines `unfoldDefinitionAt false`**, over the callees' refinements. -/
theorem callW_unfoldDefnBody (hp : WhnfDeltaProg' p) (hu : UnfoldCallees p) (n : Nat) (s₀ : St)
    (a₀ : AState) (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv) (MM : ModeMaps)
    (eb e nm po pl value us : Word) (lps : List NIdx) (hC : CoreS dn s₀.mem a₀ vis fe MM eb)
    (he : HW e) (hnm : HW nm) (hv : HW value) (hus : HW us)
    (hlps : hslice? (erecP s₀.mem) po.toNat pl.toNat = some lps) (r : List Word) (m' : Mem)
    (h : callW p n "unfold_defn_body" [e, nm, po, pl, value, us] s₀.mem = some (r, m')) :
    CoreRef (unfoldDefinitionAt false (decE e) (decI nm) lps (decE value) (decI us)) a₀ decOptR dn
      s₀.mem vis fe MM eb r m' ResW := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW
    (unfoldDefnBody_spec p hp.toWhnfDeltaProg (n + 1) s₀ e nm po pl value us) h
  rw [udbW.arm1] at hW
  -- app_count_at: the number of arguments
  rcases h1 : callW p n "app_count_at" [e, 4000000000] s₀.mem with _ | ⟨r₁, m₁⟩ <;>
    simp only [h1, udbW.k_app_count_at.none, udbW.k_app_count_at.arm1, reduceCtorEq] at hW
  obtain ⟨t₁, ht₁, -, hm₁, hac⟩ := triple_of_callW
    (appCountAtL_spec p hu.appCountAt n ⟨s₀.mem, Locals.init []⟩ e 4000000000) h1
  have hm1 : m₁ = s₀.mem := by rw [← ht₁, hm₁]
  subst hm1
  obtain ⟨-, hna, -, -⟩ := acaW_ok hC.arena.base he hac
  have hfu : (4000000000 : Word).toNat = coreWalkFuel := rfl
  rw [hfu] at hna
  -- lams_upto: the β count
  rcases h2 : callW p n "lams_upto" [r₁.headD 0, value] s₀.mem with _ | ⟨r₂, m₂⟩ <;>
    simp only [h2, udbW.k_lams_upto.none, reduceCtorEq] at hW
  obtain ⟨hm2, hlu, hjle⟩ := callW_lamsUpto p hp.lamsUpto n s₀.mem a₀ hC.arena.base _ _ hv r₂ m₂ h2
  subst hm2
  by_cases hj0 : r₂.headD 0 = 0
  · -- no β step: the value applied to the spine, then `headRedex`
    rw [udbW.k_lams_upto.arm1 p n _ _ _ _ _ _ _ _ _ hj0] at hW
    rw [hj0] at hlu
    rcases h3 : callW p n "const_val_at" [nm, po, pl, value, us] s₀.mem with _ | ⟨r₃, m₃⟩ <;>
      simp only [h3, udbW.k_const_val_at.none, udbW.k_const_val_at.arm1, reduceCtorEq] at hW
    obtain ⟨hok3, ⟨M3, hS3, hK3, hSt3⟩, hres3, hrh3⟩ := callW_constValAt p hp.toWhnfDeltaProg
      hu.instLP n s₀ a₀ dn vis fe MM eb nm po pl value us lps hC hnm hv hus hlps r₃ m₃ h3
    have hrun3 := AM.run_of_ok _ _ hok3
    rw [hres3] at hrun3
    simp only [decH] at hrun3
    rcases h4 : callW p n "get_app_args" [e] m₃ with _ | ⟨r₄, m₄⟩ <;>
      simp only [h4, udbW.k_get_app_args.none, udbW.k_get_app_args.arm1, reduceCtorEq] at hW
    obtain ⟨t₄, ht₄, -, hfr₄, hgrew4, -, -, xs, hxrun, hsp⟩ := triple_of_callW
      (getAppArgs_refines p hp.spine n ⟨m₃, Locals.init []⟩ _ hS3.arena.base e he hS3.spn) h4
    subst ht₄
    have hS4 : CoreS dn t₄.mem _ vis fe M3 eb :=
      hS3.frame_stk hfr₄ (fun b hb => by simpa using hb) (fun x hx => by simpa using hx)
    rcases h5 : callW p n "mk_app_n" [r₃.headD 0, r₄.headD 0, r₄.tail.headD 0] t₄.mem with _ | ⟨r₅, m₅⟩ <;>
      simp only [h5, udbW.k_mk_app_n.none, reduceCtorEq] at hW
    obtain ⟨hok5, hD5, hres5, hfr5, hhw5⟩ := callW_mkAppN p hp.spine n ⟨t₄.mem, Locals.init []⟩ _
      hS4.arena (r₃.headD 0) (r₄.headD 0) (r₄.tail.headD 0) xs.toArray hrh3 hsp r₅ m₅ h5
    rw [List.toList_toArray] at hok5 hD5 hres5
    have hcpl : cpl (AM.st (mkAppN (decE (r₃.headD 0)) xs)
        (AM.st (constValAt (decI nm) lps (decE value) (decI us)) a₀)) =
        cpl (AM.st (constValAt (decI nm) lps (decE value) (decI us)) a₀) := by
      have := Keeps.run (keeps_cpl_mkAppNFrom (decE (r₃.headD 0)) xs.toArray 0)
        (a := AM.st (constValAt (decI nm) lps (decE value) (decI us)) a₀)
        (by rw [mkAppNFrom_eq_mkAppN, List.toList_toArray]; exact AM.run_of_ok _ _ hok5)
      simpa using this
    have hS5 := hS4.of_app hD5 hcpl hfr5
    have hrun5 := AM.run_of_ok _ _ hok5
    rw [hres5] at hrun5
    have hfr6 : MemFrame [SPN] [136] m₅ (m₅.set64 CTL 136 (rdW (s₀.mem.arr64 CTL) 136)) :=
      (MemFrame.setCtl m₅ 136 _).mono (by simp) (by simp)
    have hS6 := hS5.frame_stk hfr6 (fun b hb => by simpa using hb) (fun x hx => by simpa using hx)
    have hgrew6 : StackGrew s₀.mem m₅ :=
      (hSt3.toGrew.trans hgrew4).trans (StackKept.of_app_frame hfr5).toGrew
    have hSt6 := StackKept.restoreG' hgrew6
    by_cases h4v : tagW (r₃.headD 0) = 4
    · -- the value is a redex: `head_beta`
      rw [udbW.k_mk_app_n.arm1 p n _ _ _ _ h4v] at hW
      rcases h7 : callW p n "head_beta" [r₅.headD 0] (m₅.set64 CTL 136 (rdW (s₀.mem.arr64 CTL) 136))
        with _ | ⟨r₇, m₇⟩ <;> simp only [h7, udbW.k_head_beta.none, udbW.k_head_beta.arm1,
          udbW.j1.arm1, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hW
      obtain ⟨hr0, hr, hm⟩ := hW
      obtain ⟨hok7, hA7, hres7, hrh7⟩ := callW_headBeta p hp hu.lamBody hu.instRange n
        ⟨m₅.set64 CTL 136 (rdW (s₀.mem.arr64 CTL) 136), Locals.init []⟩ _ dn vis fe M3 eb _ hS6 hhw5 r₇ m₇ h7
      have hrun7 := AM.run_of_ok _ _ hok7
      rw [hres7] at hrun7
      have htag : ((decE (r₃.headD 0)).tag == ETag.app) = true := by
        rw [decE_tag_app_beq _ hrh3]; simpa using h4v
      have hrun := udAt_run_zero hna hlu hrun3 hxrun hrun5
        (by rw [headRedex_false_app htag]; exact hrun7)
      refine CoreRef.of_run hrun (hm ▸ CoreAfter.comp hK3 hSt6 hA7) ?_ ?_
      · simp only [decOptR, decOpt, ← hr0, ← hr]; simp [decH]
      · unfold ResW HW; rw [← hr0, ← hr]; exact ⟨by decide, hrh7⟩
    · rw [udbW.k_mk_app_n.arm2 p n _ _ _ _ h4v, udbW.j1.arm1] at hW
      simp only [Option.some.injEq, Prod.mk.injEq] at hW
      obtain ⟨hr0, hr, hm⟩ := hW
      have htag : ((decE (r₃.headD 0)).tag == ETag.app) = false := by
        rw [decE_tag_app_beq _ hrh3]; simpa using h4v
      have hrun := udAt_run_zero hna hlu hrun3 hxrun hrun5
        (by rw [headRedex_false_not htag]; rfl)
      refine CoreRef.of_run hrun ⟨M3, hm ▸ hS6, hK3, hm ▸ hSt6⟩ ?_ ?_
      · simp only [decOptR, decOpt, ← hr0, ← hr]; simp
      · unfold ResW HW; rw [← hr0, ← hr]; exact ⟨by decide, hhw5⟩
  -- the β steps: the body under `j` λs, the first `j` arguments substituted
  rw [udbW.k_lams_upto.arm2 p n _ _ _ _ _ _ _ _ _ hj0] at hW
  rcases h3 : callW p n "const_body_at" [nm, po, pl, value, us, r₂.headD 0] s₀.mem with _ | ⟨r₃, m₃⟩ <;>
    simp only [h3, udbW.k_const_body_at.none, udbW.k_const_body_at.arm1, reduceCtorEq] at hW
  obtain ⟨hok3, ⟨M3, hS3, hK3, hSt3⟩, hres3, hrh3⟩ := callW_constBodyAt p hp.toWhnfDeltaProg
    hu.lamBody hu.instLP n s₀ a₀ dn vis fe MM eb nm po pl value us (r₂.headD 0) lps hC hnm hv hus
    hlps r₃ m₃ h3
  have hrun3 := AM.run_of_ok _ _ hok3
  rw [hres3] at hrun3
  rcases h4 : callW p n "get_app_args" [e] m₃ with _ | ⟨r₄, m₄⟩ <;>
    simp only [h4, udbW.k_get_app_args_2.none, reduceCtorEq] at hW
  obtain ⟨t₄, ht₄, -, hfr₄, hgrew4, hao, htop4, xs, hxrun, hsp⟩ := triple_of_callW
    (getAppArgs_refines p hp.spine n ⟨m₃, Locals.init []⟩ _ hS3.arena.base e he hS3.spn) h4
  subst ht₄
  have hS4 : CoreS dn t₄.mem _ vis fe M3 eb :=
    hS3.frame_stk hfr₄ (fun b hb => by simpa using hb) (fun x hx => by simpa using hx)
  have hsz : xs.toArray.size = (r₄.tail.headD 0).toNat := hsp.size
  have hlo : (r₄.headD 0).toNat + (r₄.tail.headD 0).toNat ≤ (spTop t₄.mem).toNat := by
    have hb := hsp.bound
    have hspn := hS4.spn
    rw [htop4, ← hao, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]; exact Nat.le_refl _
  -- q, the substituted arguments
  obtain ⟨q, hqW, hqn, hqle, hqj⟩ : ∃ q : Word,
      udbW.j2 p n (r₁.headD 0) (r₂.headD 0) (rdW (s₀.mem.arr64 CTL) 136) (r₄.headD 0)
        (r₄.tail.headD 0) q (r₃.headD 0) t₄.mem = some (r.headD 0, r.tail.headD 0, s'.mem) ∧
      q.toNat = clampTo (r₂.headD 0).toNat xs.toArray.size ∧ q ≤ r₄.tail.headD 0 ∧ q ≤ r₂.headD 0 := by
    by_cases hlt : r₂.headD 0 < r₄.tail.headD 0
    · rw [udbW.k_get_app_args_2.arm1 p n _ _ _ _ _ _ hlt] at hW
      refine ⟨r₂.headD 0, hW, ?_, UInt64.le_of_lt hlt, UInt64.le_refl _⟩
      have : (r₂.headD 0).toNat < (r₄.tail.headD 0).toNat := hlt
      simp only [clampTo, hsz, this, ↓reduceIte]
    · rw [udbW.k_get_app_args_2.arm2 p n _ _ _ _ _ _ hlt] at hW
      refine ⟨r₄.tail.headD 0, hW, ?_, UInt64.le_refl _, UInt64.not_lt.mp hlt⟩
      have : ¬ (r₂.headD 0).toNat < (r₄.tail.headD 0).toNat := hlt
      simp only [clampTo, hsz, this, ↓reduceIte]
  clear hW
  rw [udbW.j2.arm1] at hqW
  rcases h5 : callW p n "inst_list" [r₃.headD 0, r₄.headD 0, q, 0] t₄.mem with _ | ⟨r₅, m₅⟩ <;>
    simp only [h5, udbW.k_inst_list.none, reduceCtorEq] at hqW
  have h5' : callW p n "inst_list" [r₃.headD 0, r₄.headD 0 + 0, q - 0, 0] t₄.mem = some (r₅, m₅) := by
    simpa using h5
  obtain ⟨hok5, ⟨M5, hS5, hK5, hSt5⟩, hres5, hr5⟩ := bp_inst p hu.instRange n hS4 hrh3 UInt64.zero_le
    hqle hsp hlo h5'
  rw [hqn] at hok5 hres5 hS5
  have hrun5 := AM.run_of_ok _ _ hok5
  rw [hres5] at hrun5
  have hlu' : (lamsUpto (r₁.headD 0).toNat (decE value)).run a₀ = .ok ((r₂.headD 0).toNat, a₀) := hlu
  have hj0' : (r₂.headD 0).toNat ≠ 0 := fun h0 => hj0 (UInt64.toNat_inj.mp (by simpa using h0))
  simp only [decH] at hrun3 hrun5
  have hrun := udAt_run_beta hna hlu' hj0' hrun3 hxrun hrun5
  have hgrew5 : StackGrew s₀.mem m₅ := (hSt3.toGrew.trans hgrew4).trans hSt5.toGrew
  by_cases hmj : r₁.headD 0 = r₂.headD 0
  · -- all arguments substituted
    rw [udbW.k_inst_list.arm1 p n _ _ _ _ _ _ _ _ hmj] at hqW
    simp only [Option.some.injEq, Prod.mk.injEq] at hqW
    obtain ⟨hr0, hr1, hm⟩ := hqW
    have hmj' : (r₁.headD 0).toNat = (r₂.headD 0).toNat := by rw [hmj]
    simp only [hmj', ↓reduceIte] at hrun
    have hfr6 : MemFrame [SPN] [136] m₅ (m₅.set64 CTL 136 (rdW (s₀.mem.arr64 CTL) 136)) :=
      (MemFrame.setCtl m₅ 136 _).mono (by simp) (by simp)
    refine CoreRef.of_run hrun ⟨M5, hm ▸ hS5.frame_stk hfr6 (fun b hb => by simpa using hb)
      (fun x hx => by simpa using hx), hK3.trans hK5, hm ▸ StackKept.restoreG' hgrew5⟩ ?_ ?_
    · simp only [decOptR, decOpt, ← hr0, ← hr1]; simp
    · unfold ResW HW; rw [← hr0, ← hr1]; exact ⟨by decide, hr5⟩
  -- the other arguments applied, up to `min m n`
  have hmj' : ¬ (r₁.headD 0).toNat = (r₂.headD 0).toNat := fun h0 => hmj (UInt64.toNat_inj.mp h0)
  simp only [hmj', ↓reduceIte] at hrun
  obtain ⟨hi, hqW', hhin, hhile, hqhi⟩ : ∃ hi : Word,
      udbW.j3 p n (rdW (s₀.mem.arr64 CTL) 136) (r₄.headD 0) (r₅.headD 0) q hi m₅ =
        some (r.headD 0, r.tail.headD 0, s'.mem) ∧
      hi.toNat = clampTo (r₁.headD 0).toNat xs.toArray.size ∧ hi ≤ r₄.tail.headD 0 ∧ q ≤ hi := by
    have hjm : r₂.headD 0 ≤ r₁.headD 0 := hjle
    by_cases hlt : r₁.headD 0 < r₄.tail.headD 0
    · rw [udbW.k_inst_list.arm2 p n _ _ _ _ _ _ _ _ hmj hlt] at hqW
      refine ⟨r₁.headD 0, hqW, ?_, UInt64.le_of_lt hlt, UInt64.le_trans hqj hjm⟩
      have : (r₁.headD 0).toNat < (r₄.tail.headD 0).toNat := hlt
      simp only [clampTo, hsz, this, ↓reduceIte]
    · rw [udbW.k_inst_list.arm3 p n _ _ _ _ _ _ _ _ hmj hlt] at hqW
      refine ⟨r₄.tail.headD 0, hqW, ?_, UInt64.le_refl _, hqle⟩
      have : ¬ (r₁.headD 0).toNat < (r₄.tail.headD 0).toNat := hlt
      simp only [clampTo, hsz, this, ↓reduceIte]
  rw [udbW.j3.arm1] at hqW'
  rcases h6 : callW p n "mk_app_n_from" [r₅.headD 0, r₄.headD 0, hi, q] m₅ with _ | ⟨r₆, m₆⟩ <;>
    simp only [h6, udbW.k_mk_app_n_from.none, udbW.k_mk_app_n_from.arm1, reduceCtorEq] at hqW'
  simp only [Option.some.injEq, Prod.mk.injEq] at hqW'
  obtain ⟨hr0, hr1, hm⟩ := hqW'
  have har5 : SpineR m₅ (r₄.headD 0) (r₄.tail.headD 0) xs.toArray :=
    hsp.keep hSt5.size hSt5.below hlo hS4.spn
  have harh := har5.extract hi hhile
  obtain ⟨hok6, hD6, hres6, hfr6, hhw6⟩ := callW_mkAppNFrom p hp.spine n ⟨m₅, Locals.init []⟩ _
    hS5.arena (r₅.headD 0) (r₄.headD 0) hi q _ hr5 harh hqhi r₆ m₆ h6
  rw [hqn, hhin] at hok6 hD6 hres6
  have hcpl := Keeps.run (keeps_cpl_mkAppNFrom (decE (r₅.headD 0))
    (xs.toArray.extract 0 (clampTo (r₁.headD 0).toNat xs.toArray.size))
    (clampTo (r₂.headD 0).toNat xs.toArray.size)) (AM.run_of_ok _ _ hok6)
  have hS6 := hS5.of_app hD6 hcpl hfr6
  have hrun6 := AM.run_of_ok _ _ hok6
  rw [hres6] at hrun6
  have hclamp : clampTo (r₁.headD 0).toNat xs.toArray.size ≤ xs.toArray.size := by
    unfold clampTo; split <;> omega
  rw [StateT.run_bind, mkAppRange_eq _ _ hclamp _ _ _ rfl, hrun6] at hrun
  have hfr7 : MemFrame [SPN] [136] m₆ (m₆.set64 CTL 136 (rdW (s₀.mem.arr64 CTL) 136)) :=
    (MemFrame.setCtl m₆ 136 _).mono (by simp) (by simp)
  have hgrew7 : StackGrew s₀.mem m₆ := hgrew5.trans (StackKept.of_app_frame hfr6).toGrew
  refine CoreRef.of_run hrun ⟨M5, hm ▸ hS6.frame_stk hfr7 (fun b hb => by simpa using hb)
    (fun x hx => by simpa using hx), hK3.trans hK5, hm ▸ StackKept.restoreG' hgrew7⟩ ?_ ?_
  · simp only [decOptR, decOpt, ← hr0, ← hr1]; simp
  · unfold ResW HW; rw [← hr0, ← hr1]; exact ⟨by decide, hhw6⟩

end udb

/-! ## `unfold_defn_at`, `unfold_definition` -/

/-- The model of `unfold_definition`: `(flag, result, memory)`. -/
l_model unfoldDefinition_spec (p : Prog) (hp : WhnfDeltaProg p)
  fns [hp.unfoldDefinition ↦ unfoldDefinitionW tuple]
  specs [callW_spec p n "get_app_fn", callW_spec p n "env_find", callW_spec p n "unfold_defn_at"]
  grind [arena_grind] fold [tierW, idxW]
  extra [evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]
  finish [tierW, idxW] gen 30


/-- The twin's tail of `unfoldDefinition`, once the head is a `defnInfo` constant. -/
def unfoldTailT (n : NIdx) (us : LsIdx) (cv : IConstantVal) (value e : EIdx) : AM (Option EIdx) := do
  match ← viewLsLen us with
  | none => failDanglingLs
  | some usl =>
    if usl = cv.levelParams.length then unfoldDefinitionAt false e n cv.levelParams value us
    else pure none

theorem unfoldTail_run {a : AState} {n : NIdx} {us : LsIdx} {cv : IConstantVal} {value e : EIdx}
    {l : Nat} (hv : a.store.lss.viewLen us = some l) :
    (unfoldTailT n us cv value e).run a =
      if l = cv.levelParams.length then (unfoldDefinitionAt false e n cv.levelParams value us).run a
      else .ok (none, a) := by
  have hvl : (viewLsLen us).run a = .ok (some l, a) := by simp [viewLsLen, hv]; rfl
  simp only [unfoldTailT, StateT.run_bind, hvl, except_ok_bind]
  split <;> rfl

section uda
variable (p : Prog)

theorem callW_unfoldDefnAt (hp : WhnfDeltaProg' p) (hu : UnfoldCallees p) (n : Nat) (s₀ : St)
    (a₀ : AState) (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv) (MM : ModeMaps)
    (eb e nw usw q : Word) (cv : IConstantVal) (value : EIdx) (hint : ConLeche.ReducibilityHint)
    (hC : CoreS dn s₀.mem a₀ vis fe MM eb) (he : HW e) (hnw : HW nw) (hus : HW usw)
    (hci : decCI (erecP s₀.mem) q.toNat = some (.defnInfo cv value hint))
    (hk1 : erRd s₀.mem q = 1) (r : List Word) (m' : Mem)
    (h : callW p n "unfold_defn_at" [e, nw, usw, q] s₀.mem = some (r, m')) :
    CoreRef (unfoldTailT (decI nw) (decI usw) cv value (decE e)) a₀ decOptR dn s₀.mem vis fe MM eb r
      m' ResW := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (unfoldDefnAt_spec p hp.toWhnfDeltaProg (n + 1) s₀ e nw usw q) h
  obtain ⟨hdefn, -, -, -, -, -⟩ := decCI_split (erRdOK _) hci
  obtain ⟨cv', v', hint', hci_eq, hcv, hv', hvl⟩ := hdefn hk1
  injection hci_eq with hcv_eq hv_eq hh_eq
  subst hcv_eq hv_eq
  obtain ⟨-, -, hslice, hlen, -, -⟩ := decCV_rd_ci (erRdOK _) hcv
  by_cases g1 : tagW usw ≠ 0
  · rw [udaW.abort1 p n _ _ _ _ _ g1] at hW; cases hW
  have g1' : tagW usw = 0 := by simpa using g1
  by_cases g2 : tierW usw ≠ 0 ∧ rdW (s₀.mem.arr64 CTL) 1 = 0
  · rw [udaW.abort2 p n _ _ _ _ _ g1' g2] at hW; cases hW
  by_cases g3 : tcnt s₀.mem LVLS (tierW usw) ≤ idxW usw
  · rw [udaW.abort3 p n _ _ _ _ _ g1' g2 g3] at hW; cases hW
  -- the level list's length
  have hls : lsNodeW s₀.mem usw = [tfld s₀.mem LVLS (tierW usw) (idxW usw) 0,
      tfld s₀.mem LVLS (tierW usw) (idxW usw) 1] := by
    unfold lsNodeW
    rw [ite_eq_right (by simpa using g1'), ite_eq_right g2, ite_eq_right g3]
  have hvl' := lsNodeW_viewLen hC.arena.base hus hls
  have htail := unfoldTail_run (n := decI nw) (cv := cv) (value := value) (e := decE e) hvl'
  by_cases g4 : tfld s₀.mem LVLS (tierW usw) (idxW usw) 1 ≠ erRd s₀.mem (q + (CI.cv + CV.lpsLen))
  · rw [udaW.arm1 p n _ _ _ _ _ g1' g2 g3 g4] at hW
    simp only [Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨hr0, hr1, hm⟩ := hW
    rw [← hm]
    have hne : ¬ (tfld s₀.mem LVLS (tierW usw) (idxW usw) 1).toNat = cv.levelParams.length := by
      intro hc; apply g4; apply UInt64.toNat_inj.mp; rw [hc, hlen]
    simp only [hne, ↓reduceIte] at htail
    refine (CRef.pure hC _ htail ?_ ?_).core
    · simp only [decOptR, decOpt, ← hr0]; rfl
    · unfold ResW HW; rw [← hr0, ← hr1]; exact ⟨by decide, by decide⟩
  have g4' : tfld s₀.mem LVLS (tierW usw) (idxW usw) 1 = erRd s₀.mem (q + (CI.cv + CV.lpsLen)) := by
    simpa using g4
  rw [udaW.arm2 p n _ _ _ _ _ g1' g2 g3 g4'] at hW
  have heq : (tfld s₀.mem LVLS (tierW usw) (idxW usw) 1).toNat = cv.levelParams.length := by
    rw [g4', hlen]
  simp only [heq, ↓reduceIte] at htail
  rcases h1 : callW p n "unfold_defn_body" [e, nw, erRd s₀.mem (q + (CI.cv + CV.lpsOff)),
      erRd s₀.mem (q + (CI.cv + CV.lpsLen)), erRd s₀.mem (q + CI.defnValue), usw] s₀.mem with _ | ⟨r₁, m₁⟩
  · have h1' := h1
    simp only [erRd] at h1'
    simp only [h1', udaW.k_unfold_defn_body.none, reduceCtorEq] at hW
  have h1' := h1
  simp only [erRd] at h1'
  simp only [h1', udaW.k_unfold_defn_body.arm1, Option.some.injEq, Prod.mk.injEq] at hW
  have hv'' : value = decE (erRd s₀.mem (q + CI.defnValue)) := hv'
  have hcore := callW_unfoldDefnBody p hp hu n s₀ a₀ dn vis fe MM eb e nw _ _ _ usw cv.levelParams hC he
    hnw hvl hus hslice r₁ m₁ h1
  rw [← hv''] at hcore
  obtain ⟨hok, hA, hres, hrw⟩ := hcore
  have hz : (unfoldTailT (decI nw) (decI usw) cv value (decE e)).run a₀ =
      (unfoldDefinitionAt false (decE e) (decI nw) cv.levelParams value (decI usw)).run a₀ := htail
  obtain ⟨hok', hst', hres'⟩ := AM.congr_run hz
  obtain ⟨hr0, hr1, hm⟩ := hW
  rw [← hm]
  refine ⟨by rw [hok']; exact hok, ?_, ?_, ?_⟩
  · rw [hst']; exact hA
  · rw [hres', hres]; simp only [decOptR, hr0, hr1]
  · unfold ResW at hrw ⊢; rw [← hr0, ← hr1]; exact hrw

end uda

theorem LsStore.viewLen_eq_map (st : LsStore) (i : LsIdx) :
    st.viewLen i = (st.view i).map List.length := by
  simp only [LsStore.viewLen, LsStore.view, LsStore.persGetLen, LsTables.getLen, LsTables.get]
  split
  · split <;> simp [Option.map_map, Function.comp_def]
  · split
    · split <;> simp [Option.map_map, Function.comp_def]
    · rfl

theorem unfoldDef_run_notconst (fe : IFEnv) (e hh : EIdx) (a : AState)
    (hgf : (getAppFn coreWalkFuel e).run a = .ok (hh, a)) (ht : (hh.tag == ETag.const) = false) :
    (unfoldDefinition fe false e).run a = .ok (none, a) := by
  simp only [unfoldDefinition, StateT.run_bind, hgf, except_ok_bind, ht]; rfl

theorem unfoldDef_run_nodefn (fe : IFEnv) (e hh : EIdx) (a : AState) (n : NIdx) (us : LsIdx)
    (hgf : (getAppFn coreWalkFuel e).run a = .ok (hh, a)) (ht : (hh.tag == ETag.const) = true)
    (hv : a.store.view hh = some (.const n us))
    (hfind : ∀ cv v hint, fe.find? n ≠ some (.defnInfo cv v hint)) :
    (unfoldDefinition fe false e).run a = .ok (none, a) := by
  simp only [unfoldDefinition, StateT.run_bind, hgf, except_ok_bind, ht, ↓reduceIte,
    view_run _ _ _ hv]
  cases hf : fe.find? n with
  | none => rfl
  | some ci =>
    cases ci with
    | defnInfo cv v hint => exact absurd hf (hfind cv v hint)
    | _ => rfl

theorem unfoldDef_run_tail (fe : IFEnv) (e hh : EIdx) (a : AState) (n : NIdx) (us : LsIdx)
    (cv : IConstantVal) (value : EIdx) (hint : ConLeche.ReducibilityHint)
    (hgf : (getAppFn coreWalkFuel e).run a = .ok (hh, a)) (ht : (hh.tag == ETag.const) = true)
    (hv : a.store.view hh = some (.const n us)) (hfind : fe.find? n = some (.defnInfo cv value hint)) :
    (unfoldDefinition fe false e).run a = (unfoldTailT n us cv value e).run a := by
  simp only [unfoldDefinition, StateT.run_bind, hgf, except_ok_bind, ht, ↓reduceIte,
    view_run _ _ _ hv, hfind]
  rfl

section refs16
variable (p : Prog)

theorem callW_unfoldDefinition (hp : WhnfDeltaProg' p) (hcs : UnfoldCallees p) (n : Nat) (s₀ : St)
    (a₀ : AState) (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv) (MM : ModeMaps)
    (eb e : Word) (hC : CoreS dn s₀.mem a₀ vis fe MM eb) (he : HW e) (r : List Word) (m' : Mem)
    (h : callW p n "unfold_definition" [vis, e] s₀.mem = some (r, m')) :
    CoreRef (unfoldDefinition fe false (decE e)) a₀ decOptR dn s₀.mem vis fe MM eb r m' ResW := by
  cases n with
  | zero => rw [callW_zero] at h; cases h
  | succ n =>
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (unfoldDefinition_spec p hp.toWhnfDeltaProg (n + 1) s₀ vis e) h
  rw [unfoldDefinitionW.arm1] at hW
  cases h1 : callW p n "get_app_fn" [e] s₀.mem with
  | none => rw [h1, unfoldDefinitionW.k_get_app_fn.none] at hW; cases hW
  | some q₁ =>
  obtain ⟨r₁, m₁⟩ := q₁
  rw [h1, unfoldDefinitionW.k_get_app_fn.eq_2] at hW
  obtain ⟨t₁, ht₁, hm₁, -, hhw1, hgf⟩ := triple_of_callW
    (getAppFn_refines p hp.spine n s₀ a₀ hC.arena.base e he) h1
  have hm1 : m₁ = s₀.mem := by rw [← ht₁, hm₁]
  subst hm1
  by_cases g0 : tagW (r₁.headD 0) ≠ 3
  · rw [ite_eq_left g0] at hW
    simp only [Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨hr0, hr1, hm⟩ := hW
    rw [← hm]
    have ht : ((decE (r₁.headD 0)).tag == ETag.const) = false := by
      rw [decE_const_tag _ hhw1]; exact beq_eq_false_iff_ne.mpr g0
    refine (CRef.pure hC _ (unfoldDef_run_notconst fe _ _ a₀ hgf ht) ?_ ?_).core
    · simp only [decOptR, decOpt, ← hr0]; rfl
    · unfold ResW HW; rw [← hr0, ← hr1]; exact ⟨by decide, by decide⟩
  rw [ite_eq_right g0] at hW
  have g0' : tagW (r₁.headD 0) = 3 := by simpa using g0
  have ht : ((decE (r₁.headD 0)).tag == ETag.const) = true := by
    rw [decE_const_tag _ hhw1]; exact beq_iff_eq.mpr g0'
  by_cases g1 : tierW (r₁.headD 0) ≠ 0 ∧ rdW (s₀.mem.arr64 CTL) 1 = 0
  · rw [ite_eq_left g1] at hW; cases hW
  rw [ite_eq_right g1] at hW
  by_cases g2 : tcnt s₀.mem CONST (tierW (r₁.headD 0)) ≤ idxW (r₁.headD 0)
  · rw [ite_eq_left g2] at hW; cases hW
  rw [ite_eq_right g2] at hW
  have hvOK : viewOK s₀.mem (r₁.headD 0) CONST := ⟨g1, by simpa using g2⟩
  obtain ⟨n_, us_, hview, hn, hu, hnl, hul⟩ :=
    view_const_words s₀.mem a₀ hC.arena.base (r₁.headD 0) hhw1 hvOK g0'
  cases h2 : callW p n "env_find" [tfld s₀.mem CONST (tierW (r₁.headD 0)) (idxW (r₁.headD 0)) 0, vis] s₀.mem with
  | none => rw [h2, unfoldDefinitionW.k_env_find.none] at hW; cases hW
  | some q₂ =>
  obtain ⟨r₂, m₂⟩ := q₂
  rw [h2, unfoldDefinitionW.k_env_find.eq_2] at hW
  obtain ⟨hm2, hfind, hdec⟩ := callW_envFind p hp n ⟨s₀.mem, Locals.init []⟩ vis _ hC.env hnl r₂ m₂ h2
  subst hm2
  by_cases g3 : r₂.headD 0 = 0
  · rw [ite_eq_left g3] at hW
    simp only [Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨hr0, hr1, hm⟩ := hW
    rw [← hm]
    have hnone : fe.find? n_ = none := by
      rw [hn, hfind]; simp only [envFound, g3, ↓reduceIte]
    refine (CRef.pure hC _ (unfoldDef_run_nodefn fe _ _ a₀ n_ us_ hgf ht hview
      (fun cv v hint hh => by rw [hnone] at hh; cases hh)) ?_ ?_).core
    · simp only [decOptR, decOpt, ← hr0]; rfl
    · unfold ResW HW; rw [← hr0, ← hr1]; exact ⟨by decide, by decide⟩
  rw [ite_eq_right g3] at hW
  obtain ⟨ci, hci⟩ := hdec g3
  have hfind' : fe.find? n_ = some ci := by
    rw [hn, hfind]; simp only [envFound, g3, ↓reduceIte]; exact hci
  obtain ⟨hdefn, hndefn, -, -, -, -⟩ := decCI_split (erRdOK _) hci
  by_cases g4 : erRd s₀.mem (r₂.tail.headD 0) ≠ 1
  · erw [ite_eq_left g4] at hW
    simp only [Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨hr0, hr1, hm⟩ := hW
    rw [← hm]
    refine (CRef.pure hC _ (unfoldDef_run_nodefn fe _ _ a₀ n_ us_ hgf ht hview
      (fun cv v hint hh => hndefn g4 cv v hint (by rw [hfind'] at hh; exact Option.some.inj hh))) ?_ ?_).core
    · simp only [decOptR, decOpt, ← hr0]; rfl
    · unfold ResW HW; rw [← hr0, ← hr1]; exact ⟨by decide, by decide⟩
  erw [ite_eq_right g4] at hW
  have g4' : erRd s₀.mem (r₂.tail.headD 0) = 1 := by simpa using g4
  obtain ⟨cv, value, hint, rfl, hcv, hv', hvl⟩ := hdefn g4'
  cases h3 : callW p n "unfold_defn_at" [e, tfld s₀.mem CONST (tierW (r₁.headD 0)) (idxW (r₁.headD 0)) 0, tfld s₀.mem CONST (tierW (r₁.headD 0)) (idxW (r₁.headD 0)) 1, r₂.tail.headD 0] s₀.mem with
  | none => rw [h3, unfoldDefinitionW.k_unfold_defn_at.none] at hW; cases hW
  | some q₃ =>
  obtain ⟨r₃, m₃⟩ := q₃
  rw [h3, unfoldDefinitionW.k_unfold_defn_at.arm1] at hW
  simp only [Option.some.injEq, Prod.mk.injEq] at hW
  obtain ⟨hr0, hr1, hm⟩ := hW
  rw [← hm]
  have hci' : decCI (erecP s₀.mem) (r₂.tail.headD 0).toNat = some (.defnInfo cv value hint) := hci
  have hcore := callW_unfoldDefnAt p hp hcs n s₀ a₀ dn vis fe MM eb e _ _ (r₂.tail.headD 0) cv value hint
    hC he hnl hul hci' g4' r₃ m₃ h3
  have hrun := unfoldDef_run_tail fe (decE e) (decE (r₁.headD 0)) a₀ n_ us_ cv value hint hgf ht hview
    hfind'
  rw [hn, hu] at hrun
  obtain ⟨hok, hst, hres⟩ := AM.congr_run hrun
  obtain ⟨hok', hA, hres', hrw⟩ := hcore
  have hf : fe.find? n_ = some (.defnInfo cv value hint) := hfind'
  refine ⟨by rw [hok]; exact hok', ?_, ?_, ?_⟩
  · rw [hst]; exact hA
  · rw [hres, hres']; simp only [decOptR, ← hr0, ← hr1]
  · unfold ResW at hrw ⊢; rw [← hr0, ← hr1]; exact hrw

/-- **`unfold_definition` refines `unfoldDefinition` outside the loops.** -/
theorem unfoldDefinition_refines' (hp : WhnfDeltaProg' p) (hu : UnfoldCallees p) : UnfoldDefOK p :=
  fun n s₀ a₀ dn vis fe MM eb e hC he => CoreSpec.of_call fun r m' h =>
    callW_unfoldDefinition p hp hu n s₀ a₀ dn vis fe MM eb e hC he r m' h

end refs16


end L.Arena
