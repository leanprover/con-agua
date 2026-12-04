module

public import ConAgua.Arena.GrindAttr
public import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import ConAgua.Checker.NoVerdictTree
import all ConAgua.Arena.IndInstall
import all ConAgua.Arena.IndStream
import ConAgua.Arena.RefWalk
public import ConAgua.Arena.IndT.TailRef
public import ConAgua.Arena.LevelSimp

@[expose] public section

/-!
# `check_block_flags`' models

The generated models of `check_block_flags` (`cbfE`, unified: `block_is_rec` through its call,
`block_flags_check` through its unified model), `block_flags_check` (`bfcE`, unified:
`block_flags_agree` and `large_elim_flag_ok` lifted, the members' and the classes' checks through
their unified models), `members_flags_check` (`mfsE`), `member_flags_check` (`mfcE`),
`majors_flags_check` (`mjE`, `find_table` lifted), and the `Option` models of the lifted callees
`block_flags_agree` (`bfagW`, read-only) and `large_elim_flag_ok` (`leoW`, `lv_nz` and
`block_shape_num_ctors` through their calls). `IndT/BlockFlags`: their refinements and the contract
`CbfRefS`.
-/

noncomputable section

open ConRon.Arena
open Std.WP
open scoped Lean.Order

set_option experimental.vcgen true

namespace L.Ind

open L.Arena

/-- The lookups of `check_block_flags` and its callees. -/
structure CbfLook (p : Prog) : Prop where
  cbf : p.lookup "check_block_flags" = some checkBlockFlags
  bfc : p.lookup "block_flags_check" = some blockFlagsCheckL
  bfa : p.lookup "block_flags_agree" = some blockFlagsAgree
  leo : p.lookup "large_elim_flag_ok" = some largeElimFlagOkL
  mfc : p.lookup "member_flags_check" = some memberFlagsCheckL
  mfs : p.lookup "members_flags_check" = some membersFlagsCheckL
  mj : p.lookup "majors_flags_check" = some majorsFlagsCheckL
  node : p.lookup "lv_node" = some lvNode
  nz : p.lookup "lv_nz" = some lvNz
  nco : p.lookup "num_ctors_of" = some numCtorsOf
  nc : p.lookup "block_shape_num_ctors" = some blockShapeNumCtors
  ft : FindTableProg p

/-- **`block_flags_agree`'s model `bfagW`** (generated, read-only). -/
l_model bfagW_spec (p : Prog) (hL : CbfLook p)
  fns [hL.bfa ↦ bfagW ro]
  grind [arena_grind]

/-- **`large_elim_flag_ok`'s model `leoW`** (generated): `lv_nz` and `block_shape_num_ctors`
through their calls. -/
l_model leoW_spec (p : Prog) (hL : CbfLook p)
  fns [hL.leo ↦ leoW]
  specs [callW_spec p n "lv_nz", callW_spec p n "block_shape_num_ctors"]
  grind [arena_grind]

/-- **`member_flags_check`'s unified model `mfcE`.** -/
l_model mfcE_spec (p : Prog) (hL : CbfLook p)
  fns [hL.mfc ↦ mfcE]
  grind [arena_grind]
  extra [ld64_rdW_specE] heartbeats 1000000 unified

/-- **`members_flags_check`'s unified model `mfsE`**: `member_flags_check` through its unified
model. -/
l_model mfsE_spec (p : Prog) (hL : CbfLook p)
  fns [hL.mfs ↦ mfsE]
  specs [mfcE_spec p hL n]
  grind [arena_grind]
  extra [ld64_rdW_specE] unified

/-- **`majors_flags_check`'s unified model `mjE`**: `find_table` lifted. -/
l_model mjE_spec (p : Prog) (hL : CbfLook p)
  fns [hL.mj ↦ mjE]
  specs [callW_spec p n "find_table"]
  grind [arena_grind]
  extra [ld64_rdW_specE] unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **`block_flags_check`'s unified model `bfcE`**: `block_flags_agree` and `large_elim_flag_ok`
lifted, the members' and the classes' checks through their unified models. -/
l_model bfcE_spec (p : Prog) (hL : CbfLook p)
  fns [hL.bfc ↦ bfcE]
  specs [callW_spec p n "block_flags_agree", callW_spec p n "large_elim_flag_ok", mfsE_spec p hL n,
    mjE_spec p hL n]
  grind [arena_grind]
  extra [ld64_rdW_specE] unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **`check_block_flags`' unified model `cbfE`**: `block_is_rec` through its call,
`block_flags_check` through its unified model. -/
l_model cbfE_spec (p : Prog) (hL : CbfLook p)
  fns [hL.cbf ↦ cbfE]
  specs [bfcE_spec p hL n]
  grind [arena_grind]
  extra [ld64_rdW_specE] unified
  nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

end L.Ind

end
