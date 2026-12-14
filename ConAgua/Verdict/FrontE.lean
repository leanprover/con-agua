module

public import ConAgua.Arena.Verdict
import ConAgua.Front.ApplyDeclRefine
public import ConAgua.Arena.GrindAttr
public import ConAgua.L.GrindAttr
public import Std.Tactic.BVDecide.Normalize.BitVec
public import Std.Tactic.BVDecide.Normalize.Prop
public import ConLeche.Frontend.ExportC
public import ConLeche.Frontend.Scan.Records
import ConAgua.Front.ApplyExprRefine
public import ConAgua.Front.DeclIface
public import ConAgua.Front.StateDR

@[expose] public section

/-!
# The claim of a frontend step with a record verdict; `decl_kind`'s declines (lane `verdicts-b`,
helpers `c5`, `fr`)

`VerdictClaimR`/`VerdictClaimL`, the scanner's `safety` and quotient-kind converses (`DeclSafeR`,
`DeclQuotR`), the twin's runs at `decl_kind`'s declines: what the refinements of `decl_kind`,
`apply_decl`, `apply_dline` (`Front/ApplyDLineRef.lean`) and `apply_ind` read.
-/

open ConRon.Arena
open ConRon.Arena.Frontend
open ConLeche.Frontend hiding StateD RecordVerdict applyLine parseBytes ParseResultD
open Std.WP
open scoped Lean.Order
open L.Arena
open ConAgua.Front.FieldsLink
open L.Front.Fields (DFld)

set_option experimental.vcgen true

/-! ## The claim for a frontend step that reports a record verdict -/

namespace L.Front

/-- **The claim about a twin step with a record verdict** (`AM (StateD ⊕ RecordVerdict)`): an L
error of class `c ≠ 0` means the step fails in the monad with an error of class `c`, or returns
the verdict `.inr v` whose error (`RecordVerdict.toError`, what the line driver turns it into)
has class `c`. -/
def VerdictClaimR {β : Type} (T : AM (β ⊕ RecordVerdict)) (a : AState) (e : Err) : Prop :=
  e.cls ≠ 0 → (∃ ce, T.run a = .error ce ∧ twinCls ce = e.cls) ∨
    ∃ v a', T.run a = .ok (.inr v, a') ∧ twinCls v.toError = e.cls

/-- The same for the other order, `AM (RecordVerdict ⊕ β)` (`validateIndD`). -/
def VerdictClaimL {β : Type} (T : AM (RecordVerdict ⊕ β)) (a : AState) (e : Err) : Prop :=
  e.cls ≠ 0 → (∃ ce, T.run a = .error ce ∧ twinCls ce = e.cls) ∨
    ∃ v a', T.run a = .ok (.inl v, a') ∧ twinCls v.toError = e.cls

/-- The common record of a declaration record (all but `inductive`). -/
def declCv? : DeclRec → Option CVRec
  | .ax cv _ | .defn cv .. | .thm cv _ | .opaq cv .. | .quot cv _ => some cv
  | .ind .. => none

/-- The scanner's `safety` word, the converse half `DeclR` does not state: a definition whose
`safety` string is `safe` does not have `flag = 0` (flag `0` is another string without an escape;
an escaped spelling of `safe` has flag `2`, where `decl_kind` aborts with class `0`). -/
def DeclSafeR (d : DeclRec) (f : DFld) : Prop :=
  ∀ cv v h s, d = .defn cv v h s → s = "safe" → f.flag ≠ 0

/-- The scanner's quotient-kind converse, the half `DeclR`'s `QuotR` does not state: a `quot`
record whose kind con-leche reads as one of the four kinds does not have `flag = 0` (flag `0` is
another string without an escape, where `decl_kind` rejects as the twin does; an escaped spelling
has flag `5`, where `decl_kind` aborts with class `0`). -/
def DeclQuotR (d : DeclRec) (f : DFld) : Prop :=
  ∀ cv k, d = .quot cv k → (k = "type" ∨ k = "ctor" ∨ k = "lift" ∨ k = "ind") → f.flag ≠ 0

/-! ### The three decline sites of `decl_kind`: the twin's record verdicts -/

theorem axUnsafe_run (st : StateD) (a : AState) (cv : CVRec) (cvp : IConstantVal)
    (hpc : parseCVD st cv = pure cvp) :
    (applyRecord st (.decl (.ax cv true))).run a = .ok (.inr (.declined "unsafe axiom"), a) := by
  simp [ConRon.Arena.Frontend.applyRecord, ConRon.Arena.Frontend.applyDeclD, ConRon.Arena.Frontend.processLineCoreD, hpc]; rfl

theorem defnSafety_run (st : StateD) (a : AState) (cv : CVRec) (cvp : IConstantVal)
    (hpc : parseCVD st cv = pure cvp) (v : Nat) (h : HintsRec) (s : String) (hs : s ≠ "safe") :
    ∃ w, (applyRecord st (.decl (.defn cv v h s))).run a = .ok (.inr (.declined w), a) := by
  refine ⟨s!"definition with safety {ConLeche.Display.str s}", ?_⟩
  simp [ConRon.Arena.Frontend.applyRecord, ConRon.Arena.Frontend.applyDeclD, ConRon.Arena.Frontend.processLineCoreD, hpc]
  rfl

theorem opaqUnsafe_run (st : StateD) (a : AState) (cv : CVRec) (cvp : IConstantVal)
    (hpc : parseCVD st cv = pure cvp) (v : Nat) :
    (applyRecord st (.decl (.opaq cv v true))).run a =
      .ok (.inr (.declined "unsafe opaque declaration"), a) := by
  simp [ConRon.Arena.Frontend.applyRecord, ConRon.Arena.Frontend.applyDeclD, ConRon.Arena.Frontend.processLineCoreD, hpc]; rfl

end L.Front
