module

public import ConAgua.Checker.VerdictEntry1
import ConAgua.Checker.NoVerdictClosed
import ConAgua.Checker.PreludeRef
import ConAgua.Checker.SorryStage
import ConAgua.Checker.RomProgInit
import ConAgua.Front.FrontRunRef
import ConAgua.Verdict.FrontSafeE

@[expose] public section

/-!
# The stages' error specs: `builtin_prelude`, `front_run`, `undeclared_sorry`

`Entry1StagesE.prelude`, `.front` and `.undecl` (`Checker/VerdictEntry1.lean`): the error halves of
`builtinPrelude_ref` (`Checker/PreludeRef.lean`), of `front_run`'s refinement at the checker's
program (`frontRun_errClaim`, `Front/FrontRunRef.lean`) and of `undeclared_sorry`'s
(`undeclSorry_err`, `Checker/SorryStage.lean`).
-/

open ConRon.Arena
open ConRon.Arena.Frontend
open Std.WP
open scoped Lean.Order
open L.Arena L.Front ConAgua.Final

namespace L.Checker

/-- **`Entry1StagesE.prelude`'s statement**: `builtinPrelude_ref`'s error half. -/
theorem checker_preludeStageE : ∀ b pb sz, InputsOK b pb sz →
    StageSpecE checkerProg "builtin_prelude" [] (Q3 b (checkerRels b pb sz)) (TwinVerdict [b]) := by
  intro b pb sz hin n _hn s₀
  refine M.triple_of_run' (fun _ _ _ _ _ => trivial) fun s e hs hr hQ hk => ?_
  subst hs
  obtain ⟨sA, hA, h3⟩ := hQ
  have h3 : R3 (loadMem b pb sz) s.mem pb sA := h3
  have hc := CapsOK.keep h3.since.keep h3.since.caps
  exact TwinVerdict.prelude hA (RefC.run_err (builtinPrelude_specE checkerProg checkerProg_builtin n
      ⟨s.mem, Locals.init []⟩) (fun _ h0 h => absurd h0 h) checkerProg_nv trivial
    (builtinPrelude_ref hin.1 sA n
      ⟨h3.arena, h3.sdr, h3.twin, Nat.lt_of_lt_of_le (by decide) hc.2.1, h3.mode, h3.pinsFull,
        (hc.1 L.Front.DECL (by decide)).1⟩)
    (L.Front.callE_of_run_err (s := s) hr) hk)

/-- **`Entry1StagesE.front`'s statement**: `front_run`'s error half at the checker's program. -/
theorem checker_frontStageE : ∀ b pb sz, InputsOK b pb sz →
    StageSpecE checkerProg "front_run" [] (Q4 b (checkerRels b pb sz)) (TwinVerdict [b]) := by
  intro b pb sz hin n _hn s₀
  refine M.triple_of_run' (fun _ _ _ _ _ => trivial) fun s e hs hr hQ hk => ?_
  subst hs
  obtain ⟨sA, pre, sB, hA, hB, h4⟩ := hQ
  have h4 : R4 (loadMem b pb sz) s.mem pb pre sB := h4
  have hm : s.mem.arr8 IN = b.data := by rw [h4.since.keep.arr8]; exact loadMem_in b pb sz
  have hf := frontRun_errClaim true pre.decls b hin.1 hin.2.1 (safeLink hin.1 b hin.2.1) n s.mem sB
    ⟨hm, h4.arena, h4.sdr, h4.twin.ok, h4.twin.off, h4.twin.pins, h4.rok, h4.mode⟩
    (L.Front.callE_of_run_err hr) hk
  exact TwinVerdict.front hA hB hf

/-- **`Entry1StagesE.undecl`'s statement**: `undeclared_sorry`'s error half. -/
theorem checker_sorryStageE : ∀ b pb sz, InputsOK b pb sz →
    StageSpecE checkerProg "undeclared_sorry" [1] (Q6 b (checkerRels b pb sz)) (TwinVerdict [b]) := by
  intro b pb sz _ n _hn s₀
  refine M.triple_of_run' (fun _ _ _ _ _ => trivial) fun s e hs hr hQ hk => ?_
  subst hs
  obtain ⟨sA, pre, sB, rc, sC, ds, sD, hA, hB, hC, hD, h6⟩ := hQ
  have h6 : R6 (loadMem b pb sz) s.mem pb ds sD := h6
  obtain ⟨h1, ⟨i, hi⟩, -⟩ := undeclSorry_err h6.sorryPre hr hk
  rw [h1]
  exact TwinVerdict.undecl hA hB hC hD hi

end L.Checker
