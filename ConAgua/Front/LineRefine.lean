module

public import ConAgua.Front.Line
public import ConAgua.Front.UnescapeLink
public import ConAgua.Front.StateDR
public import ConLeche.Frontend.ExportC
public import Std.Tactic.BVDecide.Normalize.Prop
import ConAgua.Scan.LineLink

@[expose] public section

/-!
# The pieces of con-ron's per-line step

`LineStep`: con-leche's scanner reads a record `r` at `i` with `next` the position after it
(`scanLineFwd`), and con-ron's `applyRecord st r` succeeds from the arena state `a₀` with a parse
state `st'` such that the memory after is related to its arena state by `ArenaD` and to `st'` by
`StateDR`. A line's fields applied are that step: a name or level line's by `applyRec_ref`
(`ApplyRecRef.lean`), an expression line's by `applyExpr_ref` (`ApplyExprRef.lean`), a declaration
line's by `applyDLine_ref` (`ApplyDLineRef.lean`). `front_line`'s refinement is `frontLine_ref`
(`LineRef.lean`).
-/

open Std.WP
open scoped Lean.Order
open L.Arena
open L.Scan.Member L.Scan.Values L.Scan.Records L.Scan.Line L.Front.Fields
open ConLeche.Frontend hiding StateD RecordVerdict applyLine
open ConAgua.Scan ConAgua.Scan.RecordsLink ConAgua.Scan.LineLink
open ConAgua.Front.FieldsLink
open ConRon.Arena ConRon.Arena.Frontend

namespace L.Front

/-- **One line, as con-ron applies it**: the scanner reads the record `r` at `i` and the next
position `q` (the word `nx`), `r` stands where it may (`lineRecPlaced first`), `applyRecord st r`
succeeds from `a₀` with the parse state `st'`, and the memory `m` is related to the arena state
after by `ArenaD` and to `st'` by `StateDR`. -/
def LineStep (b : ByteArray) (i : USize) (first : Bool) (nx : Word) (st : StateD) (a₀ : AState)
    (m : Mem) : Prop :=
  ∃ r q st', scanLineFwd b i = .ok r q ∧ q.toUInt64 = nx ∧ lineRecPlaced first r = true ∧
    AM.ok (applyRecord st r) a₀ ∧
    AM.res (applyRecord st r) a₀ = .inl st' ∧ ArenaD m (AM.st (applyRecord st r) a₀) ∧ StateDR m st'

/-! ## Dropping a slice at the top -/

/-- **The top back to its old place** after a pool append: from the old memory, the pool grew
(by nothing new below the old top). -/
theorem grows_drop {m mP : Mem} (hok : PoolOK m) (hg : Grows m mP) : Grows m (mP.set64 CTL 0 m.top) := by
  have hPF : PFrame m (mP.set64 CTL 0 m.top) := by
    have h := PFrame.set64_both CTL 0 m.top hg.frame (by decide) (by decide)
    rwa [Mem.set64_set64_same, show m.top = rdW (m.arr64 CTL) 0 from rfl, set64_rdW_self] at h
  have h := Grows.write m _ 0 hok hPF
    (by rw [vpool_set64_ne _ _ _ _ ⟨by decide, by decide⟩]; exact hg.agree)
    (by simp only [UInt64.toNat_zero, Nat.add_zero]; exact hok.inTier)
  rwa [UInt64.add_zero, Mem.set64_set64_same] at h

/-- A frame survives the same store to `CTL[0]` on both sides. -/
theorem _root_.L.Arena.MemFrame.set0 {A : List TieredArray} {C : List Word} {m₁ m₂ : Mem} (h : MemFrame A C m₁ m₂)
    (v : Word) : MemFrame A C (m₁.set64 CTL 0 v) (m₂.set64 CTL 0 v) := by
  refine ⟨fun b hb hc => ?_, fun x hx => ?_, fun b => ?_⟩
  · rw [Mem.arr64_set64_ne _ _ _ _ _ hc, Mem.arr64_set64_ne _ _ _ _ _ hc]; exact h.arr b hb hc
  · rw [rdW_set64, rdW_set64, h.size CTL, h.ctl x hx]
  · rw [L.Mem.size64_set64, L.Mem.size64_set64, h.size b]

/-- An expression line, as `applyLine` applies it. -/
theorem applyLine_expr (st : StateD) (a₀ : AState) (i : Nat) (r : ExprRec)
    (h : AM.ok (parseExprEntryD st i r) a₀) :
    AM.ok (applyRecord st (.expr i r)) a₀ ∧
      AM.res (applyRecord st (.expr i r) : AM (StateD ⊕ RecordVerdict)) a₀ =
        .inl (AM.res (parseExprEntryD st i r) a₀) ∧
      AM.st (applyRecord st (.expr i r)) a₀ = AM.st (parseExprEntryD st i r) a₀ := by
  obtain ⟨h1, h2, h3⟩ := AM.bind_pure (parseExprEntryD st i r)
    (Sum.inl : StateD → StateD ⊕ RecordVerdict) a₀ h
  exact ⟨h1, h3, h2⟩

end L.Front
