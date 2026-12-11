module

public import ConAgua.Arena.DefEqRecEtaModels
import ConAgua.Arena.GrindAttr
import ConAgua.Arena.Verdict
import ConAgua.Checker.NoVerdictTree
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import all ConAgua.Arena.DefEq

@[expose] public section

/-!
# The generated models of `stuck_irrel`, `defeq_lazy` and `defeq_body`

Generated `unified` models only, apart from their refinements (`DefEqStuckIrrel.lean`,
`DefEqBody.lean`): they need the code and their callees' models
(`Verdict/WhnfModels7E.lean`), not the knot's refinements, so they build beside the `defeq` chain
instead of on it.
-/

open ConRon.Arena
open Std.WP
open scoped Lean.Order

set_option experimental.vcgen true

namespace L.Arena

/-- **`stuck_irrel`'s model, both outcomes** (generated; `rec_eta_cert`, `struct_eta_cert` and `struct_unit_cert`
by their unified models, `proof_irrel` through its run). -/
l_model siE_spec (p : Prog) (hf : p.lookup "stuck_irrel" = some stuckIrrelL)
    (hq : CertProg p)
  fns [hf ↦ siE list]
  specs [recE_spec p hq n, secE_spec p hq n, sucE_spec p hq n]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE] unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **`defeq_lazy`'s model, both outcomes** (generated; every callee through its run). -/
l_model lazyE_spec (p : Prog) (hf : p.lookup "defeq_lazy" = some defeqLazyL)
  fns [hf ↦ lazyE list]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE] unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **`defeq_body`'s model, both outcomes** (generated; every callee through its run). -/
l_model bodyE_spec (p : Prog) (hf : p.lookup "defeq_body" = some defeqBodyL)
  fns [hf ↦ bodyE list]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE] unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

end L.Arena
