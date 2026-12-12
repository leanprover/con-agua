module

public import ConAgua.Arena.DeclCanonView2
import ConAgua.Arena.IndInstallSpec.DomsW
public import ConAgua.Arena.DeclCanonSpec
import ConAgua.Arena.LevelView
import ConAgua.Arena.GrindAttr
import ConAgua.Arena.IndGrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import Std.WP.Tactic
import Std.WP.Triple.SpecLemmas
import all ConAgua.Arena.DeclArmsCanon
import ConAgua.L.WordOff

@[expose] public section

/-!
# `param_rename` in L (lane `decls3`, helper `decls3-canon`)

`param_rename` against `paramRename` (`pinLinkOk`'s renaming of a level parameter): pure, memory
untouched. `CtxR`: a renaming context of three `IW` handle slices.
-/

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena

/-- **The renaming context** `(po, pl, qo, ql, co, cl)`: the two parameter lists and the numerals,
three `IW` slices of handles below the pool's top. -/
structure CtxR (m : Mem) (po pl qo ql co cl : Word) (ps qs cs : List NIdx) : Prop where
  p : decHL m po.toNat pl.toNat = some ps
  q : decHL m qo.toNat ql.toNat = some qs
  c : decHL m co.toNat cl.toNat = some cs
  pt : po.toNat + pl.toNat ≤ iwTop m
  qt : qo.toNat + ql.toNat ≤ iwTop m
  ct : co.toNat + cl.toNat ≤ iwTop m

theorem CtxR.grow {m m' : Mem} {po pl qo ql co cl : Word} {ps qs cs : List NIdx}
    (h : CtxR m po pl qo ql co cl ps qs cs) (hg : IWGrow m m') :
    CtxR m' po pl qo ql co cl ps qs cs :=
  ⟨by rw [decHL_grow hg h.pt]; exact h.p, by rw [decHL_grow hg h.qt]; exact h.q,
   by rw [decHL_grow hg h.ct]; exact h.c, Nat.le_trans h.pt hg.iw, Nat.le_trans h.qt hg.iw,
   Nat.le_trans h.ct hg.iw⟩

theorem iwTop_lt (m : Mem) : iwTop m < 2 ^ 64 := UInt64.toNat_lt _

/-! ## `param_rename` -/

/-- `sl_getd(o, l, j, z)` of a handle slice is the twin's `getD j z`. -/
theorem getDW_handle' {k : IdxKind} {m : Mem} {o l : Word} {xs : List (Idx k)}
    (h : decHL m o.toNat l.toNat = some xs) (hb : o.toNat + l.toNat < 2 ^ 64) (j z : Word)
    (hz : z.toNat < 2 ^ 32) :
    (getDW m o l j z).toNat < 2 ^ 32 ∧ decI (getDW m o l j z) = xs.getD j.toNat (decI z) := by
  have hl := decHL_length m h
  unfold getDW
  by_cases hj : l ≤ j
  · have : l.toNat ≤ j.toNat := UInt64.le_iff_toNat_le.mp hj
    simp [hj, hz, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : xs.length ≤ j.toNat)]
  · have hjl : j.toNat < l.toNat := by
      have : ¬ l.toNat ≤ j.toNat := fun h' => hj (UInt64.le_iff_toNat_le.mpr h'); omega
    rw [ite_eq_right hj]
    obtain ⟨w, hw, hw32, hwd⟩ := decHL_get' h j.toNat hjl hb
    have hoj : o + j = UInt64.ofNat (o.toNat + j.toNat) := by
      apply UInt64.toNat_inj.mp; rw [UInt64.toNat_add]; simp
    rw [hoj, hw, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    exact ⟨hw32, by simp [hwd]⟩

/-- `sl_find` on a handle slice is `findIdx? (· == decI x)`. -/
theorem findW_handle {k : IdxKind} {n : Nat} {m : Mem} {o l x : Word} {r : List Word}
    {xs : List (Idx k)} (hxs : decHL m o.toNat l.toNat = some xs) (hb : o.toNat + l.toNat < 2 ^ 64)
    (hx : x.toNat < 2 ^ 32) (h : findW n m o l x = some r) :
    match xs.findIdx? (fun p => p == decI x) with
    | some i => r = [1, UInt64.ofNat i]
    | none => r = [0, 0] := by
  obtain ⟨ws, hws, rfl, hlt⟩ := slR_of_decHL m l.toNat o.toNat xs hxs hb
  simp only [UInt64.ofNat_toNat] at hws
  have := findW_ok n m o l x r ws hws h (by
    have := decHL_length m hxs
    simp only [List.length_map] at this; omega)
  rw [findIdx_map_decI x hx ws hlt]
  cases hf : ws.findIdx? (· == x) <;> rw [hf] at this <;> exact this

/-- **The model of `param_rename`** at the caller's fuel. -/
def nmW : Nat → Mem → Word → Word → Word → Word → Word → Option Word
  | 0, _, _, _, _, _, _ => none
  | n + 1, m, po, pl, co, cl, x =>
    match findW n m po pl x with
    | none => none
    | some r => if r.headD 0 = 0 then some x else some (getDW m co cl (r.tail.headD 0) x)

section specs
variable (p : Prog)

theorem paramRename_spec (hf : p.lookup "sl_find" = some slFind) (hg : p.lookup "sl_getd" = some slGetD)
    (hp : p.lookup "param_rename" = some paramRenameL) (n : Nat) (s₀ : St) (po pl co cl x : Word) :
    ⦃fun s => s = s₀⦄ invoke p (exec p n) "param_rename" [po, pl, co, cl, x]
    ⦃fun r s' => LocEq s' s₀ ∧ s'.mem = s₀.mem ∧ nmW n s₀.mem po pl co cl x = some (r.headD 0); ⊤⦄ := by
  rw [invoke_eq _ hp]
  simp only [callFn, paramRenameL]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, arena_grind, ind_grind] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs, ld64,
        slFind_spec p hf n, slGetD_specW p hg n] <;>
      finish (gen := 20) [nmW]

end specs

theorem nmW_ok {n : Nat} {m : Mem} {po pl co cl x y : Word} {ps cs : List NIdx}
    (h : nmW n m po pl co cl x = some y) (hps : decHL m po.toNat pl.toNat = some ps)
    (hcs : decHL m co.toNat cl.toNat = some cs) (hpb : po.toNat + pl.toNat < 2 ^ 64)
    (hcb : co.toNat + cl.toNat < 2 ^ 64) (hx : x.toNat < 2 ^ 32) :
    y.toNat < 2 ^ 32 ∧ decI y = L.Ind.paramRename ps cs (decI x) := by
  cases n with
  | zero => simp [nmW] at h
  | succ n =>
  simp only [nmW] at h
  rcases hf : findW n m po pl x with _ | r <;> simp only [hf, reduceCtorEq] at h
  have hr := findW_handle hps hpb hx hf
  unfold L.Ind.paramRename
  by_cases h0 : r.headD 0 = 0
  · rw [ite_eq_left h0] at h
    simp only [Option.some.injEq] at h; subst h
    cases hi : ps.findIdx? (fun p => p == decI x) with
    | none => simpa [hi] using hx
    | some i => rw [hi] at hr; simp [hr] at h0
  · rw [ite_eq_right h0] at h
    simp only [Option.some.injEq] at h; subst h
    cases hi : ps.findIdx? (fun p => p == decI x) with
    | none => rw [hi] at hr; simp [hr] at h0
    | some i =>
      rw [hi] at hr
      subst hr
      have hil : i < ps.length := by
        exact (List.findIdx?_eq_some_iff_findIdx_eq.mp hi).1
      have hi64 : (UInt64.ofNat i).toNat = i := by
        have := decHL_length m hps
        simp; omega
      have := getDW_handle' hcs hcb (UInt64.ofNat i) x hx
      simp only [List.tail_cons, List.headD_cons, hi64] at this ⊢
      exact this

/-- **`param_rename` refines `paramRename`**: pure, memory untouched. -/
theorem paramRename_refines (p : Prog) (hf : p.lookup "sl_find" = some slFind)
    (hg : p.lookup "sl_getd" = some slGetD)
    (hp : p.lookup "param_rename" = some paramRenameL) (n : Nat) (s₀ : St) (po pl co cl x : Word)
    (ps cs : List NIdx) (hps : decHL s₀.mem po.toNat pl.toNat = some ps)
    (hcs : decHL s₀.mem co.toNat cl.toNat = some cs) (hpb : po.toNat + pl.toNat < 2 ^ 64)
    (hcb : co.toNat + cl.toNat < 2 ^ 64) (hx : x.toNat < 2 ^ 32) :
    ⦃fun s => s = s₀⦄ invoke p (exec p n) "param_rename" [po, pl, co, cl, x]
    ⦃fun r s' => LocEq s' s₀ ∧ s'.mem = s₀.mem ∧ (r.headD 0).toNat < 2 ^ 32 ∧
      decI (r.headD 0) = L.Ind.paramRename ps cs (decI x); ⊤⦄ := by
  refine triple_post (paramRename_spec p hf hg hp n s₀ po pl co cl x) ?_
  rintro r s' ⟨hl, hm, hr⟩
  obtain ⟨h1, h2⟩ := nmW_ok hr hps hcs hpb hcb hx
  exact ⟨hl, hm, h1, h2⟩

/-! ## Readers the callers share -/

theorem viewL_run' {a : AState} {h : LIdx} {v : LNodeView} (hv : a.store.lss.ls.view h = some v) :
    (viewL h).run a = .ok (v, a) := by
  have hv' : a.store.ls.view h = some v := hv
  simp [viewL, hv', StateT.run_bind, StateT.run_get]; rfl

theorem lvView {m : Mem} {a : AState} (hR : ArenaR m a) {u : Word} (hu : u.toNat < 2 ^ 32)
    (hne : lvNodeW m u ≠ []) :
    ∃ v, (viewL (decI u)).run a = .ok (v, a) ∧ lvNodeW m u = lvEnc v := by
  obtain ⟨v, hv⟩ := lview_of_lvNodeW hR hu hne
  exact ⟨v, viewL_run' hv, lvNodeW_store hR hu hv⟩

theorem decW0B_of {m : Mem} {r : List Word} {b : Bool} (h : r.headD 0 = if b then 1 else 0) :
    decW0B m r b := by
  cases b <;> (simp only [decW0B]; rw [h]; simp)

end L.Ind
