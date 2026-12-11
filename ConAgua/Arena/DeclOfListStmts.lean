module

public import ConAgua.Arena.DeclStrStmts
public import ConAgua.Arena.DeclDivModSpec.PureRun
import ConAgua.Arena.DeclByteEqs
import ConAgua.Arena.DeclDivModSpec.Cons
import ConAgua.Arena.DeclDivModSpec.CertTwoEqs
import ConAgua.Arena.IndCopy2
import ConAgua.Arena.DeclNatGate
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import ConAgua.Census.Attr
import all ConAgua.Arena.DeclArmsStr

@[expose] public section

/-!
# The `String.ofList`/`Char.ofNat` certificates' statements under `StageR` (lane `ronsync17`,
helper `ronsync17-oflist2`)

The builders of `DeclArmsStr.lean` ("The old string-literal rule's certificates"), each a
`CallRef` of its twin (con-ron's `DeclCheck.lean`, task #662), in the pattern of `DeclStrStmts.lean`:
the straight-line builders by `Sim.ntB` chains over their callees' refinements; the statements as
`StmtL` slices of `rec3` records `[hyps.off, hyps.len, concl]` (`DeclDivModSpec/PureRun.lean`).
The gate past the reads (`DeclOfListAt.lean`) reads `ofListBytesEq_ref` and
`ofListCertStmtsAt_ref`.
-/

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena

/-- The lookups of the statements' builders. -/
structure OfListStmtsProg (p : Prog) : Prop extends StrStmtsProg p where
  lOfBA : p.lookup "of_ba" = some ofBAL
  lEqStr : p.lookup "eq_str" = some eqStrL
  lOfListCtxRest : p.lookup "of_list_ctx_rest" = some ofListCtxRest
  lOfListCtx : p.lookup "of_list_ctx" = some ofListCtxL
  lOfListStepTys : p.lookup "of_list_step_tys" = some ofListStepTys
  lOfListStep : p.lookup "of_list_step" = some ofListStepL
  lOfListStepsGo : p.lookup "of_list_steps_go" = some ofListStepsGoL
  lOfListSteps : p.lookup "of_list_steps" = some ofListStepsL
  lOfListCertStmts : p.lookup "of_list_cert_stmts" = some ofListCertStmtsL
  lCharOfNatCertStmts : p.lookup "char_of_nat_cert_stmts" = some charOfNatCertStmtsL
  lOfListCertStmtsAt : p.lookup "of_list_cert_stmts_at" = some ofListCertStmtsAtL
  lOfListBytesEq : p.lookup "of_list_bytes_eq" = some ofListBytesEqL

/-- A pair of handle words `(r[0], r[1])`. -/
def decW2E (_m : Mem) (r : List Word) (x : EIdx × EIdx) : Prop :=
  H (r.headD 0) ∧ H (r.tail.headD 0) ∧ decI (r.headD 0) = x.1 ∧ decI (r.tail.headD 0) = x.2

section stmts
variable {vis : Word} {fe : IFEnv} {p : Prog}

/-- **`of_list_bytes_eq(v)` refines `ofListBytesEq`**: the two sides of `String.ofList`'s bytes'
comparison. -/
@[refines ConRon.Arena.ofListBytesEq]
theorem ofListBytesEq_ref (hX : OfListStmtsProg p) (v : Word) :
    CallRef p "of_list_bytes_eq" [v] (fun m s => StageR vis fe m s ∧ H v)
      (ofListBytesEq (decE v)) (KeepPost vis fe decW2E) := by
  sorry

/-- **`of_list_cert_stmts_at(c, v)` refines `ofListCertStmtsAt`**: the statements at the
definition of `c`, a `StmtL` slice (`decStmtL`). -/
@[refines ConRon.Arena.ofListCertStmtsAt]
theorem ofListCertStmtsAt_ref (hX : OfListStmtsProg p) (c v : Word) :
    CallRef p "of_list_cert_stmts_at" [c, v] (fun m s => StageR vis fe m s ∧ H c ∧ H v)
      (ofListCertStmtsAt (decI c) (decE v)) (KeepPost vis fe decStmtL) := by
  sorry

end stmts

end L.Ind
