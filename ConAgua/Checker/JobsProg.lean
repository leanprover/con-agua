module

public import ConAgua.Checker.LoopProg
public import ConAgua.Checker.JobsClosed
import ConAgua.Checker.LoopProgTac
meta import ConAgua.Checker.LoopProg
meta import ConAgua.Checker.JobsClosed
meta import ConAgua.Checker.IndMemoClosed
meta import ConAgua.Checker.LoopProgInd
import all ConAgua.Arena.CheckerL
import all ConAgua.Arena.Scratch
import all ConAgua.Arena.CoreCaches
import all ConAgua.Arena.IndIface
import all ConAgua.Arena.IndInstall
import all ConAgua.Arena.MemoLib

@[expose] public section

/-!
# The jobs' program facts at the substituted checker program

`JobProg` (`Arena/Jobs.lean`) at `Prog.subPB bs checkerProg`: the lookups, the bracket, the write
set (`Checker/JobsClosed.lean`, through `closedW_subPB`), and given `check_decl`'s facts `CdProg`
(the core area's bundles at the checker's program).
-/

namespace L.Checker

open L L.Arena L.Rom L.Compiler ConRon.Arena

/-- **The jobs' program facts at the substituted checker program**, given `check_decl`'s
(`CdProg`) there. -/
theorem checkerProg_jobProgPB (bs : List UInt8) {pins : List INatOpPinSet}
    {dn : NIdx → Option ConLeche.Name} {ds : Array IDeclaration}
    (hcdP : CdProg pins dn ds (Prog.subPB bs checkerProg)) :
    JobProg pins dn ds (Prog.subPB bs checkerProg) := by
  have hcd : ∃ F, "check_decl" ∈ F ∧ closedA (Prog.subPB bs checkerProg) cdA cdC F = true :=
    let ⟨F, h, hc⟩ := checkerProg_cdW; ⟨F, h, closedW_subPB bs hc⟩
  refine ⟨?_, ?_, hcdP, ?_, ?_, hcd, ?_⟩
  · chk_lk
  · chk_lk
  · prog_bundle []
  · chk_lk
  · chk_lk

end L.Checker
