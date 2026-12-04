module

public import ConAgua.Verdict.WhnfModels7E
import ConAgua.Arena.GrindAttr
import ConAgua.Arena.Verdict
import ConAgua.Checker.NoVerdictTree
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import all ConAgua.Arena.DefEq

@[expose] public section

/-!
# The generated models of recursor η (`rec_major_eta`, `rec_eta_partial`, `iota_rec_spine`,
`rec_eta_tele`, `rec_eta_cert`)

Generated `unified` models only, apart from their refinements (`DefEqRecEta.lean`): the knot's
slots and `whnf_app_iota` through their runs.
-/

open ConRon.Arena
open Std.WP
open scoped Lean.Order

set_option experimental.vcgen true

namespace L.Arena

/-- **`rec_major_eta`'s model, both outcomes** (generated). -/
l_model rmeE_spec (p : Prog) (hp : CertProg p)
  fns [hp.rme ↦ rmeE list]
  specs [callW_spec p n "env_find"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, ld64_rdW_specT, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE] unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **`rec_eta_partial`'s model, both outcomes** (generated; `rec_major_eta` by its model). -/
l_model repE_spec (p : Prog) (hp : CertProg p)
  fns [hp.rep ↦ repE list]
  specs [callW_spec p n "get_app_fn", callW_spec p n "env_find", callW_spec p n "app_count_at",
    rmeE_spec p hp n]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, ld64_rdW_specT, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE] unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **`iota_rec_spine`'s model, both outcomes** (generated; `whnf_app_iota` through its run). -/
l_model irsE_spec (p : Prog) (hp : CertProg p)
  fns [hp.irs ↦ irsE list]
  specs [callW_spec p n "head_and_args"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, ld64_rdW_specT, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE] unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **`rec_eta_tele`'s model, both outcomes** (generated; `iota_rec_spine` by its model, the knot's
slots through their runs). -/
l_model retE_spec (p : Prog) (hp : CertProg p)
  fns [hp.ret ↦ retE list]
  specs [irsE_spec p hp n, callW_spec p n "intern_fvar", callW_spec p n "inst1",
    callW_spec p n "mk_app", callW_spec p n "abs_entry", callW_spec p n "mk_lam"]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, ld64_rdW_specT, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE] unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **`rec_eta_cert`'s model, both outcomes** (generated; `rec_eta_partial` and `rec_eta_tele` by
their models). -/
l_model recE_spec (p : Prog) (hp : CertProg p)
  fns [hp.cert ↦ recE list]
  specs [callW_spec p n "io_neutral", repE_spec p hp n, retE_spec p hp n]
  grind [arena_grind] fold [tierW, idxW]
  extra [ld64_rdW_specE, ld64_rdW_specT, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE] unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

end L.Arena
