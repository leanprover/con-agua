module

public import ConAgua.Arena.DeclCanonLvl
import ConAgua.Arena.GrindAttr
import ConAgua.Arena.IndGrindAttr
import ConAgua.L.GrindAttr
import ConAgua.Arena.RecCheckSpec.ErToIwWStage
import ConAgua.Arena.IndInstallSpec.DomsW
import Std.WP.Tactic
import ConAgua.L.ModelGen
import Std.WP.Triple.SpecLemmas
public import ConAgua.Arena.DeclCvg
import all ConAgua.Arena.DeclArmsCanon
import ConAgua.L.WordOff
import ConAgua.Arena.FVarRangeRefine
import ConAgua.Arena.RecLayout.CIDec

@[expose] public section

/-!
# Constants: `cv_lps` under the stage relation (lane `decls3`, helper `decls3-canon`)
-/

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena

theorem allocW_mem' {m m1 : Mem} {q k : Word} (h : allocW m k = some (q, m1)) :
    m1 = allocMem m k := by
  simp only [allocW] at h
  have h1 : ¬ m.len64 IW < rdW (m.arr64 CTL) 200 := fun h1 => by simp [h1] at h
  have h2 : ¬ m.len64 IW - rdW (m.arr64 CTL) 200 < k := fun h2 => by simp [h1, h2] at h
  simp only [h1, h2, ite_false, Option.some.injEq, Prod.mk.injEq] at h
  exact h.2.symm

theorem erCopyW_size (n : Nat) : ∀ (m m' : Mem) (d s l : Word), erCopyW n m d s l = some m' →
    ∀ b, (m'.arr64 b).size = (m.arr64 b).size := by
  induction n with
  | zero => intro m m' d s l h; simp [erCopyW] at h
  | succ n ih =>
    intro m m' d s l h b
    by_cases hl : l = 0
    · rw [erCopyW_nil n m d s l hl] at h; cases h; rfl
    · rw [erCopyW_step n m d s l hl] at h
      rw [ih _ _ _ _ _ h b]
      exact L.Mem.size64_set64 _ _ _ _ _

theorem erToIwW_size {n : Nat} {m m' : Mem} {o l : Word} {r : List Word}
    (h : erToIwW n m o l = some (r, m')) : ∀ b, (m'.arr64 b).size = (m.arr64 b).size := by
  simp only [erToIwW] at h
  rcases hal : allocW m l with _ | ⟨q, m1⟩ <;> simp only [hal, reduceCtorEq] at h
  rcases hcp : erCopyW (n - 1) m1 q o l with _ | m2 <;> simp only [hcp, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
  obtain ⟨-, rfl⟩ := h
  intro b
  have hm1 : m1 = allocMem m l := allocW_mem' hal
  rw [erCopyW_size _ _ _ _ _ _ hcp b, hm1]
  exact (allocMem_frame m l).size b

/-- `cv_lps` under the stage relation: the level parameters as a fresh `IW` slice. -/
theorem cvLpsW_ok {vis : Word} {fe : IFEnv} {a : AState}
    {n : Nat} {m m' : Mem} {q : Word} {r : List Word} {cv : IConstantVal}
    (h : L.Arena.cvLpsW n m q = some (r, m')) (hS : StageR vis fe m a)
    (hq : decCV (erecP m) q.toNat = some cv) :
    StageR vis fe m' a ∧ IWGrow m m' ∧ decRL (fun m => decHL m) 0 m' r cv.levelParams ∧
      (∀ b, (m'.arr64 b).size = (m.arr64 b).size) := by
  cases n with
  | zero => simp [L.Arena.cvLpsW] at h
  | succ n =>
  rw [L.Arena.cvLpsW_step] at h
  obtain ⟨-, -, hsl, -, -⟩ := decCV_rd (erRdOK m) hq
  have h' : erToIwW n m (erRd m (q + CV.lpsOff)) (erRd m (q + CV.lpsLen)) = some (r, m') := h
  obtain ⟨hS', hg, hdl, htop, -⟩ := erToIwW_stage h' hS hsl
  have e0 : r.getD 0 0 = r.headD 0 := by cases r <;> rfl
  have e1 : r.getD 1 0 = r.tail.headD 0 := by rcases r with _ | ⟨_, _ | _⟩ <;> rfl
  refine ⟨hS', hg, ⟨by rw [e0, e1]; exact hdl, by rw [e0, e1, htop]; exact Nat.le_refl _⟩, erToIwW_size h⟩

end L.Ind
