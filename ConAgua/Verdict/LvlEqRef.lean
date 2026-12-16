module

import ConAgua.Arena.IndRealLvlC
public import ConAgua.Arena.GrindAttr
import ConAgua.Arena.IndRealLvlT
import ConAgua.Arena.RefWalk
public import ConAgua.Arena.TwinStep
public import ConRon.Bridge.Inductives.Run

@[expose] public section

/-!
# `lvl_eq_c` read by a caller's unified model

A caller's unified model reads `lvl_eq_c` (outside the verdict closure) through its lifted run,
`K (liftE (callW p n "lvl_eq_c" [u, v] m))` (with `callW_spec` among its specs), or through its
call, `K (callE p n "lvl_eq_c" [u, v] m)` (without); `RefE.bindLvlEq` and `RefE.bindLvlEqE`
refine them against the twin's `lvlEq? u v >>= g` by `lvlEqC_simTE` (`lvlEqC_simC` under
`StageC`); the call's errors are of class `0` (`NVAt`). The post `LvlEqPost` carries
`lvlEq?`'s run, the word, the `StageT` package, and the `StageC` package as a conditional field.
-/

open ConRon.Arena

noncomputable section

namespace L.Arena

open L.Ind

/-- A callee outside the verdict closure: its errors are of class `0` (`callE_nv`). -/
def NVAt (p : Prog) (f : FnName) : Prop :=
  ∀ n args m e, callE p n f args m = .error e → e.cls = 0

/-- What `lvl_eq_c` gives besides the twin's answer `b` (from `m`, `a`): `lvlEq?`'s run, the word,
the stage relation, the growth, the frame (only the core's memos); under `StageC` and `AbsOK`
before, both after and the twin's step a `PStep`. -/
structure LvlEqPost (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv) (u v : Word)
    (m : Mem) (a : AState) (w : Word) (m' : Mem) (b : Bool) (a' : AState) : Prop where
  run : (lvlEq? (decI u) (decI v)).run a = .ok (b, a')
  res : w = if b then 1 else 0
  stage : StageT dn vis fe m' a'
  grow : IWGrow m m'
  mfr : MFr [] [] m m'
  stageC : ∀ env, StageC dn vis fe env m a → AbsOK m →
    StageC dn vis fe env m' a' ∧ AbsOK m' ∧ ConRon.Bridge.Inductives.PStep a a'

/-- **A lifted `lvl_eq_c`, then the rest**, both outcomes: the call's `none` is class `0`, its
return `lvlEq?`'s run with `LvlEqPost`. -/
theorem RefE.bindLvlEq {α β : Type} {G : Prop} {p : Prog} (hcl : CoreStageClosed p)
    (hL : LvlCacheProg p) (n : Nat) {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv}
    {m : Mem} {a : AState} {u v : Word} (hS : StageT dn vis fe m a) (hu : HW u) (hv : HW v)
    {lu lv : ConLeche.Level} (hdu : denoteL a.store.ls (decI u) = some lu)
    (hdv : denoteL a.store.ls (decI v) = some lv)
    {K : Except Err (List Word × Mem) → Except Err α} (hK : ∀ e, K (.error e) = .error e)
    {g : Bool → AM β} {R : α → β → AState → Prop}
    (h : ∀ r m' b a', callW p n "lvl_eq_c" [u, v] m = some (r, m') →
      LvlEqPost dn vis fe u v m a (r.headD 0) m' b a' → RefE G (K (.ok (r, m'))) (g b) a' R) :
    RefE G (K (liftE (callW p n "lvl_eq_c" [u, v] m))) (lvlEq? (decI u) (decI v) >>= g) a R := by
  refine RefE.bindLift hK fun r m1 h1 => ?_
  obtain ⟨b, a1, hrun, hSt, hg, hdec⟩ := lvlEqC_simTE p hcl hL n hS u v hu hv lu lv hdu hdv r m1 h1
  refine ⟨b, a1, hrun, h r m1 b a1 h1 ⟨hrun, hdec, hSt, hg,
    MFr.of_frame (run_memFrame hcl.lvl (by decide) (run_of_callW h1)).1 coreStageA_stage coreStageC_stage,
    fun env hC hA => ?_⟩⟩
  obtain ⟨x', a1', hrun', hC1, -, -, hA1, hP⟩ :=
    lvlEqC_simC p hcl hL n hC hA u v hu hv lu lv hdu hdv r m1 h1
  rw [hrun] at hrun'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun')
  exact ⟨hC1, hA1, hP⟩

/-- **A `lvl_eq_c` call, then the rest**, both outcomes: the call's errors are of class `0`
(`NVAt`), its return `lvlEq?`'s run with `LvlEqPost`. -/
theorem RefE.bindLvlEqE {α β : Type} {G : Prop} {p : Prog} (hcl : CoreStageClosed p)
    (hL : LvlCacheProg p) (n : Nat) {dn : NIdx → Option ConLeche.Name} {vis : Word} {fe : IFEnv}
    {m : Mem} {a : AState} {u v : Word} (hS : StageT dn vis fe m a) (hu : HW u) (hv : HW v)
    {lu lv : ConLeche.Level} (hdu : denoteL a.store.ls (decI u) = some lu)
    (hdv : denoteL a.store.ls (decI v) = some lv) (hnv : G → NVAt p "lvl_eq_c")
    {K : Except Err (List Word × Mem) → Except Err α} (hK : ∀ e, K (.error e) = .error e)
    {g : Bool → AM β} {R : α → β → AState → Prop}
    (h : ∀ r m' b a', callE p n "lvl_eq_c" [u, v] m = .ok (r, m') →
      LvlEqPost dn vis fe u v m a (r.headD 0) m' b a' → RefE G (K (.ok (r, m'))) (g b) a' R) :
    RefE G (K (callE p n "lvl_eq_c" [u, v] m)) (lvlEq? (decI u) (decI v) >>= g) a R := by
  refine RefE.bindCall (Q := fun b a1 x => LvlEqPost dn vis fe u v m a (b.1.headD 0) b.2 x a1) hK
    (fun hG _ h1 => ErrClaim.of_cls0 (hnv hG _ _ _ _ h1)) (fun b h1 => ?_)
    fun r1 m1 x a1 h1 _ hQ => h r1 m1 x a1 h1 hQ
  obtain ⟨x, a1, hrun, hSt, hg, hdec⟩ := lvlEqC_simTE p hcl hL n hS u v hu hv lu lv hdu hdv b.1 b.2 h1
  refine ⟨x, a1, hrun, hrun, hdec, hSt, hg,
    MFr.of_frame (run_memFrame hcl.lvl (by decide) (run_of_callW h1)).1 coreStageA_stage coreStageC_stage,
    fun env hC hA => ?_⟩
  obtain ⟨x', a1', hrun', hC1, -, -, hA1, hP⟩ :=
    lvlEqC_simC p hcl hL n hC hA u v hu hv lu lv hdu hdv b.1 b.2 h1
  rw [hrun] at hrun'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj hrun')
  exact ⟨hC1, hA1, hP⟩

end L.Arena

end
