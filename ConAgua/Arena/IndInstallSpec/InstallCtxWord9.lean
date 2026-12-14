module

public import ConAgua.Arena.IndPartsSpec.PartsConsPL
public import ConAgua.Arena.IndSumSpec.SumProg
import ConAgua.Arena.RecClassSpec.MjProg
import ConAgua.Arena.IndPosSpec.NestKeyMap
import ConAgua.Arena.RecSim

@[expose] public section

/-!
# InstallCtxWord9

`absOneAM`, `installCtxWord9`, `PSlR0`, `PSlR0.grow`, `PSlR0.nil`, `PSlR0.pslr` and the lemmas only they use.
-/

noncomputable section

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena

local notation "V" => ConLeche.CheckMode.verified

/-- One constructor's fields' universes, as the twin computes them after its level check. -/
def absOneAM (fe : IFEnv) (ctx : NestCtx) (b : Bool) (nF : Nat) (tyN : EIdx) : AM Unit := do
  let xq ← unwrapOr (← openPisAtFvarsF nF tyN (ctx.hiAt 0))
    (.internal "direct rec: abstracted constructor fields")
  let _ ← checkStructFieldSortsI V fe b false ctx.sort (ctx.hiAt 0) xq.1 [] nF
  pure ()

/-- A context word decoded below the tops. -/
theorem installCtxWord9 {m : Mem} {ctx : Word} {c : NestCtx}
    (hc : DecB (fun m => decCtx m ctx.toNat) m c) (hsz : (m.arr64 IW).size < 2 ^ 64) :
    HW (rdW (m.arr64 IW) (ctx + 9)) ∧ decI (rdW (m.arr64 IW) (ctx + 9)) = c.sort := by
  have hcT : decCtx (truncM m) ctx.toNat = some c := hc
  obtain ⟨-, -, -, -, -, h9, -⟩ := decCtx_some hcT
  obtain ⟨-, h9'⟩ := L.Ind.iwH_truncM_some h9
  obtain ⟨v, hv, hv32, hve⟩ := iwH_rdW_at (w := ctx) (k := 9) h9' hsz
  rw [show (UInt64.ofNat 9 : Word) = 9 from rfl] at hv
  rw [hv]; exact ⟨hv32, hve⟩

/-- A pointer slice decoded below the tops, below the top unless empty (an empty slice's offset is
whatever its record holds). -/
def PSlR0 {α : Type} (f : Mem → Nat → Option α) (xs : List α) (o l : Word) (m : Mem) : Prop :=
  DecB (fun m => decPL m (f m) o.toNat l.toNat) m xs ∧ (l = 0 ∨ o.toNat + l.toNat ≤ iwTop m)

theorem PSlR0.grow {α : Type} {f : Mem → Nat → Option α} (hf : ∀ q, OMono (fun m => f m q))
    {xs : List α} {o l : Word} {m m' : Mem} (h : PSlR0 f xs o l m) (hg : IWGrow m m') : PSlR0 f xs o l m' :=
  ⟨h.1.grow (OMono.decPL hf _ _) hg, h.2.imp id fun h2 => Nat.le_trans h2 hg.iw⟩

theorem PSlR0.nil {α : Type} {f : Mem → Nat → Option α} {xs : List α} {o l : Word} {m : Mem}
    (h : PSlR0 f xs o l m) (hl : l = 0) : xs = [] := by
  have h1 := h.1; simp only [DecB, hl] at h1
  simpa [decPL] using h1.symm

theorem PSlR0.pslr {α : Type} {f : Mem → Nat → Option α} {xs : List α} {o l : Word} {m : Mem}
    (h : PSlR0 f xs o l m) (hl : l ≠ 0) : PSlR f xs o l m := ⟨h.1, h.2.resolve_left hl⟩

/-- The lookups of the fields' universes at the holes. -/
structure AbsProg (p : Prog) : Prop where
  hiAt : p.lookup "nest_ctx_hi_at" = some nestCtxHiAt
  one : p.lookup "check_abs_ctor_sorts_one" = some checkAbsCtorSortsOne
  abs : p.lookup "check_abs_ctor_sorts" = some checkAbsCtorSorts
  all : p.lookup "check_abs_ctor_sorts_all" = some checkAbsCtorSortsAll
  sum : SumProg p

end L.Ind

end
