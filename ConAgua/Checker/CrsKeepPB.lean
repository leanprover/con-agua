module

public import ConAgua.Arena.JustifyRef7
public import ConAgua.Checker.ArmsT
public import ConAgua.Checker.IndLeaves
meta import ConAgua.Checker.LoopProgTac
meta import ConAgua.Checker.JobsClosed
meta import ConAgua.Checker.ArmsT
meta import ConAgua.Checker.Prog
meta import ConAgua.Arena.Jobs
import all ConAgua.Arena.Abs1
import all ConAgua.Arena.BasisL
import all ConAgua.Arena.IndDeclConsts
import all ConAgua.Arena.IndStream
import all ConAgua.Arena.AppStore
import all ConAgua.Arena.ArRange
import all ConAgua.Arena.ArRangeSpec
import all ConAgua.Arena.BVarStore
import all ConAgua.Arena.BvarB
import all ConAgua.Arena.CheckerL
import all ConAgua.Arena.ConsLib
import all ConAgua.Arena.ConsPresize
import all ConAgua.Arena.ConstStore
import all ConAgua.Arena.ConstsResolveF
import all ConAgua.Arena.CoreCaches
import all ConAgua.Arena.CoreLevels
import all ConAgua.Arena.CoreWalks
import all ConAgua.Arena.DeclApd
import all ConAgua.Arena.DeclArms
import all ConAgua.Arena.DeclArmsCanon
import all ConAgua.Arena.DeclArmsNat
import all ConAgua.Arena.DeclStep
import all ConAgua.Arena.DefEq
import all ConAgua.Arena.Env
import all ConAgua.Arena.ExprMk
import all ConAgua.Arena.FVarRange
import all ConAgua.Arena.FVarStore
import all ConAgua.Arena.ForallStore
import all ConAgua.Arena.Freeze
import all ConAgua.Arena.HasFvar
import all ConAgua.Arena.ImaxStore
import all ConAgua.Arena.IndIface
import all ConAgua.Arena.IndInstall
import all ConAgua.Arena.IndParts
import all ConAgua.Arena.IotaFrame
import all ConAgua.Arena.IotaRel
import all ConAgua.Arena.JustifyIface
import all ConAgua.Arena.Needs
import all ConAgua.Arena.Justify
import all ConAgua.Arena.JustifySide
import all ConAgua.Checker.CompareEntry
import all ConAgua.Arena.FreezeCmp
import all ConAgua.Checker.CmpSeqEntry
import all ConAgua.Arena.IndPos
import all ConAgua.Arena.IndPos2
import all ConAgua.Arena.IndSum
import all ConAgua.Arena.Infer
import all ConAgua.Arena.InferFieldSort
import all ConAgua.Arena.Inst1
import all ConAgua.Arena.Inst1Spec
import all ConAgua.Arena.InstLP
import all ConAgua.Arena.InstList
import all ConAgua.Arena.InstListSpec
import all ConAgua.Arena.Knot
import all ConAgua.Arena.LamStore
import all ConAgua.Arena.LetStore
import all ConAgua.Arena.LevelApd
import all ConAgua.Arena.LevelEquiv
import all ConAgua.Arena.LevelHeap
import all ConAgua.Arena.LevelIntern
import all ConAgua.Arena.LevelNorm
import all ConAgua.Arena.LevelFlat
import all ConAgua.Arena.LevelNormGo
import all ConAgua.Arena.LevelNz
import all ConAgua.Arena.LevelStore
import all ConAgua.Arena.LevelSubstL
import all ConAgua.Arena.LevelSubstLP
import all ConAgua.Arena.LevelZero
import all ConAgua.Arena.FoldL
import all ConAgua.Arena.LiftL
import all ConAgua.Arena.LsStore
import all ConAgua.Arena.MaxStore
import all ConAgua.Arena.MemoLib
import all ConAgua.Arena.NAnonStore
import all ConAgua.Arena.NNumStore
import all ConAgua.Arena.NStrStore
import all ConAgua.Arena.NatAdd
import all ConAgua.Arena.NatLeaf
import all ConAgua.Arena.NatArms
import all ConAgua.Arena.NatBits
import all ConAgua.Arena.NatCmp
import all ConAgua.Arena.NatDiv
import all ConAgua.Arena.NatDivKstep
import all ConAgua.Arena.NatDivSubmul
import all ConAgua.Arena.NatDivWord
import all ConAgua.Arena.NatGcd
import all ConAgua.Arena.NatMul
import all ConAgua.Arena.NatPow
import all ConAgua.Arena.NatShl
import all ConAgua.Arena.NatShr
import all ConAgua.Arena.NatSub
import all ConAgua.Arena.ParamStore
import all ConAgua.Arena.Pins
import all ConAgua.Arena.Prelude
import all ConAgua.Arena.ProjStore
import all ConAgua.Arena.PropRead
import all ConAgua.Arena.RecCheck
import all ConAgua.Arena.RecClass
import all ConAgua.Arena.RecGen
import all ConAgua.Arena.Refine
import all ConAgua.Arena.Rom
import all ConAgua.Arena.RomCI
import all ConAgua.Arena.RomExpr
import all ConAgua.Arena.RomItems
import all ConAgua.Arena.RomLevel
import all ConAgua.Arena.RomLevels
import all ConAgua.Arena.RomPins
import all ConAgua.Arena.Scratch
import all ConAgua.Arena.SortStore
import all ConAgua.Arena.Store
import all ConAgua.Arena.StrLit
import all ConAgua.Arena.StripTele
import all ConAgua.Arena.StubInd
import all ConAgua.Arena.StubNames
import all ConAgua.Arena.TeleLift
import all ConAgua.Arena.Walk
import all ConAgua.Arena.WalkLeaves
import all ConAgua.Arena.WalkLift
import all ConAgua.Arena.WalkScope
import all ConAgua.Arena.WhnfCore
import all ConAgua.Arena.WhnfCoreApp
import all ConAgua.Arena.WhnfDelta
import all ConAgua.Arena.WhnfEntry
import all ConAgua.Arena.WhnfIota
import all ConAgua.Arena.WhnfIotaRec
import all ConAgua.Arena.WhnfM2C
import all ConAgua.Arena.WhnfProj
import all ConAgua.Arena.WhnfSpineArgs
import all ConAgua.Arena.WhnfSpineRefine
import all ConAgua.Arena.ZeroStore
import all ConAgua.Checker.Entry
import all ConAgua.Checker.Hoist
import all ConAgua.Checker.Prelude
import all ConAgua.Checker.SorryUse
import all ConAgua.Checker.Presize
import all ConAgua.Front.Apply
import all ConAgua.Front.ApplyDecl
import all ConAgua.Front.ApplyExpr
import all ConAgua.Front.Driver
import all ConAgua.Front.Fields
import all ConAgua.Front.FieldsDecl
import all ConAgua.Front.IdTable
import all ConAgua.Front.IndApply
import all ConAgua.Front.IndFields
import all ConAgua.Front.Line
import all ConAgua.Front.LineRec
import all ConAgua.Front.NatDec
import all ConAgua.Front.Unescape
import all ConAgua.L.Examples
import all ConAgua.Rom.CIConst
import all ConAgua.Rom.CIRead
import all ConAgua.Rom.PinRead
import all ConAgua.Rom.PinReadSpec
import all ConAgua.Scan.Key
import all ConAgua.Scan.Leaves
import all ConAgua.Scan.Line
import all ConAgua.Scan.Lit
import all ConAgua.Scan.Member
import all ConAgua.Scan.Records
import all ConAgua.Scan.Str
import all ConAgua.Scan.Utf8
import all ConAgua.Scan.Values
import all ConAgua.Scan.Esc
import all ConAgua.Scan.Skip
import all ConAgua.Arena.NatSized
import all ConAgua.Arena.DeclArmsByte
import all ConAgua.Arena.DeclArmsStr
import all ConAgua.Arena.LitProj

@[expose] public section

/-!
# The memory `check_record_sol`'s route keeps, at the checker's program (lane compare)

`CrsKeep` (`Arena/JustifyRef7.lean`) at the substituted checker program from two write sets,
each one kernel check over the program (`prog_all`):
* `check_decl`'s call closure (`kdFns`, which holds `erec_ci`, `check_constant_val`,
  `basis_names_ok` and `env_push`) writes a step's write set but the walks' memos (`NDM`, `CSM`)
  and their stamps (`CTL[220]`, `CTL[222]`): a frame of a step that keeps `WalkMem`
  (`WalkMem.frame`); the inductive memos through `IndMemoClosed` (`callW_indMemos`);
* `justify_why`'s call closure (`jwFns`) writes a step's write set but the inductive stage's memos
  (`imA`, `imC`'s exclusions): a frame of a step that keeps `IndMemos` (`IndMemos.frame`).

The two lists are the call closures in `checkerProg`, literal (`kdFns` 1559 functions, `jwFns`
192; a closure script as `scripts/core_fns.lean` with these roots prints them).
-/

namespace L.Checker

open L.Arena L.Ind L.Compiler L.Rom ConRon.Arena

/-! ## `check_decl`'s closure: a step's write set without the walks' memos -/

/-- The call closure of `check_decl` in `checkerProg`, a literal list (1559 functions). -/
def kdFns : List FnName := ["ab_clear", "ab_find", "ab_fvb", "ab_node", "ab_put", "abs_app",
  "abs_entry", "abs_forall", "abs_go", "abs_lam", "abs_let", "abs_proj", "abstract1_fast",
  "abstract_prefix", "abstract_prefix_list", "add_1", "add_n", "all_level_params_defined",
  "alpd_go", "alpd_ls", "and_n", "ann_eq", "ann_ident", "ann_ident_body", "ann_ident_val",
  "ann_witness", "apd_clear", "apd_find", "apd_put", "app_count", "app_count_at", "app_fill",
  "app_fill_n", "app_find", "app_hole", "app_of_const", "app_push", "ar_app", "ar_entry",
  "ar_forall", "ar_go", "ar_lam", "ar_let", "ar_node", "ar_proj", "array_mk_ty_ok", "array_ty_ok",
  "arrow_consts", "aux_rule_fire", "b_eq", "base_row_get", "basis_name_hit", "basis_name_hit_go",
  "basis_name_unreserved", "basis_names_error", "basis_names_ok", "bb_go", "bb_memo", "bb_node",
  "beta_peel", "binder_dom", "binder_pair", "bit_vec_fin_ok", "ble_true", "block_caps_at",
  "block_caps_at_er_copy", "block_caps_at_er_copy_go", "block_caps_ctor_names", "block_caps_fin",
  "block_caps_head", "block_caps_one", "block_constants", "block_counts", "block_counts_head",
  "block_counts_pure", "block_ctors", "block_ctors_go", "block_ctors_groups", "block_flag_recs",
  "block_flags_agree", "block_flags_all", "block_flags_check", "block_flags_of", "block_formers",
  "block_formers_go", "block_groups", "block_groups_go", "block_groups_one", "block_has_name",
  "block_is_rec", "block_is_rec_go", "block_is_rec_member", "block_large_elim_allowed",
  "block_link_ok_at", "block_links_ok", "block_links_ok_go", "block_member_counts",
  "block_member_counts_find", "block_member_counts_go", "block_names_eq", "block_names_unreserved",
  "block_nest_ctx", "block_nested_bit", "block_nested_bit_go", "block_reads_at", "block_rec",
  "block_rec_got", "block_rec_lps_ok", "block_rec_lps_ok_go", "block_rec_lps_one",
  "block_rec_name_set_ok", "block_rec_names_unreserved", "block_rec_split_own_aux",
  "block_rec_want", "block_rec_want_aux_names", "block_recs", "block_shape_all_ctors",
  "block_shape_all_ctors_go", "block_shape_bounded_prop", "block_shape_ctor_groups",
  "block_shape_ctors_copy", "block_shape_ctors_of", "block_shape_declared",
  "block_shape_derived_flags", "block_shape_fin", "block_shape_flags_at", "block_shape_formers",
  "block_shape_large", "block_shape_lps", "block_shape_major_idx_at", "block_shape_member_ctors",
  "block_shape_member_names", "block_shape_members_of", "block_shape_n_idxs",
  "block_shape_names_of", "block_shape_nest_ctx", "block_shape_no_prop", "block_shape_no_rules",
  "block_shape_num_ctors", "block_shape_pack", "block_shape_proj_allowed",
  "block_shape_proj_members", "block_shape_recs_of", "block_shape_result_sort",
  "block_shape_rule_prefix_at", "block_shape_seal", "block_shape_tail", "block_shape_with_members",
  "block_shape_with_sort", "block_split", "block_split_ctors", "block_split_recs", "block_table",
  "block_tables", "bm_clear", "bm_find", "bm_put", "bool_ctor_ok", "bool_ctor_typed", "bvar_b",
  "bvar_find", "bvar_push", "byte_array_mk_ty_ok", "byte_array_of_list", "byte_array_supported",
  "byte_array_supported_rest", "byte_array_ty_ok", "byte_eq_ctx", "byte_eq_ctx_rest",
  "byte_eqs_get", "byte_eqs_of_nat", "byte_eqs_size", "byte_field_ok", "byte_list_cons",
  "byte_list_nil", "byte_lit_cons_spine", "byte_lit_data", "byte_lit_stored", "byte_lit_supported",
  "byte_nat", "byte_op_env_fail", "byte_op_equations", "byte_op_guard", "byte_op_guard_of_nat",
  "byte_op_has", "byte_op_stored_ok", "byte_op_tower_ok", "byte_op_ty", "byte_table_ok",
  "byte_tower_ok", "bytes_onto", "param_rename", "caps_eq", "caps_eq_a", "caps_eq_b", "caps_eq_c", "cb_clear", "cb_find", "cb_put",
  "cert_ctx", "cert_ctx_main", "cert_ctx_pins", "cert_div_mod", "cert_div_mod_eqs",
  "cert_div_mod_guards", "cert_eq", "cert_gcd", "cert_guard", "cert_halves", "cert_land",
  "cert_lor", "cert_lor_rhs", "cert_rec_rhs", "cert_shift_left", "cert_shift_right", "cert_two_eqs",
  "cert_utf8_valid", "cert_xor", "cert_xor_rhs", "certify_eqs", "char_code",
  "char_of_nat_cert_stmts", "char_of_nat_env_guard", "char_of_nat_env_names", "char_of_nat_ok",
  "char_tower_ok", "char_ty_ok", "check_abs_ctor_sorts", "check_abs_ctor_sorts_all",
  "check_abs_ctor_sorts_one", "check_block", "check_block_agree", "check_block_agree_one",
  "check_block_bound", "check_block_classes", "check_block_classes_count",
  "check_block_classes_keys", "check_block_classes_one_per_member", "check_block_ctors",
  "check_block_doms_at", "check_block_flags", "check_block_idx_sorts", "check_block_inds",
  "check_block_names", "check_block_pass", "check_block_pass_rec", "check_block_positivity",
  "check_block_positivity_init", "check_block_rec", "check_block_tables", "check_block_tail",
  "check_block_tail_stream", "check_block_tele", "check_block_teles", "check_byte_op",
  "check_byte_op_at_fe2", "check_byte_op_eqs", "check_constant_val", "check_decl",
  "check_decl_axiom", "check_decl_defn", "check_decl_kind", "check_decl_opaque", "check_decl_quot",
  "check_decl_thm", "check_defn_val", "check_div_mod_certs", "check_div_mod_pin",
  "check_div_mod_pin_at", "check_div_mod_pin_at_fe2", "check_div_mod_pin_loop",
  "check_div_mod_pin_value", "check_field_sort_bound", "check_guard_rows", "check_ind_decl",
  "check_of_list_certs_at", "check_of_list_gate", "check_of_list_gate_at",
  "check_of_list_gate_at_fe2", "check_of_list_loop", "check_opaque_val", "check_proj_guard",
  "check_quot_record", "check_reduce_pin", "check_reduce_pin_pre", "check_spine_at",
  "check_str_cert_loop", "check_str_cert_pin", "check_str_certs", "check_str_certs_at",
  "check_struct_doms_at", "check_struct_field_sorts_i", "check_struct_proj_table",
  "check_struct_proj_table_scoped", "check_structural_nat_pin", "check_structural_nat_pin_at_fe2",
  "check_sum_ctor", "check_sum_ctor_tail", "check_sum_ctors", "check_sum_tele", "check_tele_certs",
  "check_thm_val", "check_type_pins", "ci_at_lps", "ci_eq", "ci_eq_rest", "ci_to_cv",
  "class_const_ok", "class_const_ok_header", "class_const_ok_lit", "class_ctor_of",
  "class_ctor_of_nfs", "class_ctors_of", "class_fe_r", "class_fe_r_go", "class_fe_r_rec",
  "class_fields_agree", "class_fields_of", "class_fields_of_go", "class_fields_of_hits",
  "class_former_ty", "class_gen_ih_parts", "class_gen_major", "class_gen_major_ci",
  "class_gen_major_open", "class_gen_major_tail", "class_gen_minor_ci", "class_gen_minor_ty",
  "class_gen_minor_ty_body", "class_gen_minor_ty_close", "class_gen_minor_ty_concl",
  "class_gen_minor_ty_concl2", "class_gen_minor_ty_ih1", "class_gen_minor_ty_ih1_close",
  "class_gen_minor_ty_ih1_tail", "class_gen_minor_ty_ihs_go", "class_gen_mot_var",
  "class_gen_motive_ty", "class_gen_prefix_binders", "class_gen_prefix_binders_find_ctor",
  "class_gen_prefix_binders_find_ctor_go", "class_gen_prefix_binders_slot_minor",
  "class_gen_prefix_binders_slot_motive", "class_gen_prefix_binders_slots_go", "class_gen_rec_ty",
  "class_gen_rec_ty_tail", "class_gen_rule", "class_gen_rule_body", "class_gen_rule_call1",
  "class_gen_rule_call1_close", "class_gen_rule_call1_tail", "class_gen_rule_calls_go",
  "class_gen_rule_close", "class_gen_rule_find_slot", "class_gen_rule_find_slot_go",
  "class_gen_rule_pvars_go", "class_gen_slot_var", "class_key_canon", "class_key_canon_go",
  "class_key_of", "class_key_of_closed", "class_leaf_at", "class_majors", "class_minor_slot",
  "class_minor_slot_go", "class_n_pc_of", "class_nodes_agree", "class_of_motive_var", "class_read",
  "class_read_classes", "class_read_finish", "class_read_minor", "class_read_minor_finish",
  "class_read_minor_ih1", "class_read_minor_ihs", "class_read_minor_tail", "class_read_mot_pos",
  "class_read_motive_slot", "class_read_n_slots", "class_read_rec_cls", "class_read_slot",
  "class_read_slot_motive", "class_read_slots", "class_read_slots_next", "class_read_slots_snoc",
  "class_rec_of", "class_rec_ty_check", "class_rec_ty_ok", "class_rec_ty_ok_guards",
  "class_rec_tys_ok", "class_recs_rules_ok", "class_recs_rules_ok_go", "class_rule_check",
  "class_rule_check_domains", "class_rule_check_guards", "class_rule_ok", "class_rules_ok",
  "class_rules_ok_one", "class_seeds", "class_slot_is_minor", "class_stream_recs", "classes_ctors",
  "classes_nfs", "close_lams", "close_lams_go", "close_telescope", "close_telescope_go",
  "cons_block_ctors", "cons_block_inds", "cons_block_recs_bare_temp", "cons_block_recs_temp",
  "cons_sum_ctors", "const_body_at", "const_e", "const_e_zero", "const_find", "const_named", "const_push",
  "const_ty_at", "const_val_at", "consts_resolve_all", "consts_resolve_ffast", "copy_n", "cr_leaf",
  "cr_lit_pins", "crf_go", "crm_clear", "crm_find", "crm_put", "ct_clear", "ct_find", "ct_put",
  "ctl_get", "ctor_family", "ctor_head_against", "ctor_info_rec", "ctor_levels_at", "ctor_member",
  "ctor_target", "ctor_target_for", "ctor_view", "ctors_have_name", "ctors_lps_ok",
  "ctors_params_ok", "cv_at_lps", "cv_clear", "cv_eq", "cv_find", "cv_lps", "cv_new", "cv_put",
  "de_clear", "de_find", "de_put", "dec_len", "decl_stores_string", "declined_at_definition",
  "defeq", "defeq_arg", "defeq_binders", "defeq_binders_inner", "defeq_body", "defeq_domain",
  "defeq_e", "defeq_lazy", "defeq_list", "defeq_list_rev", "defeq_lst", "defeq_no_fvars",
  "defeq_offset", "defeq_proj_pair", "defeq_spine", "defeq_spine2", "defeq_stuck", "defeq_tail",
  "defn_lp_free", "defn_lp_free_ty_is", "defn_value", "delta_quick", "depth", "depth_go",
  "depth_node", "der_b", "der_bv", "dind_copy", "div_2by1", "div_add", "div_kstep", "div_mod1",
  "div_mod_cert_applied", "div_mod_cert_guard", "div_mod_cert_proofs", "div_mod_cert_stmts",
  "div_mod_cert_stmts_at", "div_mod_certs_guard", "div_mod_certs_guard_go", "div_mod_decl_pin",
  "div_mod_env_guard", "div_mod_pin_guard", "div_mod_slot", "div_mod_type_pins", "div_modk",
  "div_norm", "div_recip", "div_submul", "dlp_copy", "dp_clear", "dp_find", "dp_put", "e_view",
  "eidx_copy_upto", "ek_copy", "ensure_sort", "ensure_sort_core", "env_find", "env_pop_temp",
  "env_push", "env_push_table", "env_row_get", "env_row_set", "env_set_flags", "eq_at1",
  "eq_stored", "eq_str", "er_copy", "er_copy_er", "er_from_iw", "er_from_iw_go", "er_put_ci",
  "er_sl_at", "er_sl_eq", "er_slice_eq", "er_to_iw", "erase_each", "erase_fvar_tys", "erec_alloc",
  "erec_ci", "erec_push", "erec_put", "eta_cert", "eta_cert_body", "eta_cert_ty",
  "eta_ctor_partial", "eta_ctor_partial_fam", "eta_ctor_shape", "eta_fab_args", "eta_projs",
  "eta_rescue_table", "expr_drop_vars", "expr_drop_vars_list", "expr_get_d", "expr_lvl_eq",
  "expr_view_ok", "fab_scope_ok", "family_key_check", "family_key_checks", "family_telescope",
  "field_body_ok", "field_doms_resolve", "find_pinned", "find_pinned_cv", "find_proj", "find_rule",
  "find_table", "fire_levels_at", "fl_clear", "fl_find", "fl_go", "fl_node", "fl_put",
  "flush_caches", "fm_clear", "fm_find", "fm_put", "forall_find", "forall_push",
  "former_def_headed", "former_never_zero", "former_never_zero_at", "former_res_sort",
  "former_sort_loop", "former_z", "formers_lps_ok", "fr_go", "fr_memo", "fr_node", "fv_map_at",
  "fvar_b", "fvar_find", "fvar_head", "fvar_push", "fvar_type_d", "fvar_type_ds", "gcd_step",
  "gen_rec_check", "gen_rec_check_any_no_member", "gen_rec_check_former_tys",
  "gen_rec_check_former_tys_c", "gen_rec_check_minor_ok", "gen_rec_check_pop_all",
  "gen_rec_check_prep", "generated_fire", "get_app_args", "get_app_args_f", "get_app_fn",
  "get_app_fn_f", "get_app_spine", "ground_guards", "has_fvar", "has_fvar_fast",
  "has_loose_b_var_b_fast", "has_loose_b_var_b_go", "has_loose_b_var_b_ins", "has_loose_bvar_in",
  "has_loose_bvar_in_go", "has_str_lit_go", "hb_clear", "hb_find", "hb_put", "head_and_args", "head_beta",
  "head_hint", "head_is_proj", "head_proof_const", "head_proof_proj", "head_proof_pw",
  "head_type_const", "head_type_pw", "head_type_res", "hint_eq", "hint_lt", "i1l_app", "i1l_clear",
  "i1l_find", "i1l_forall", "i1l_go", "i1l_lam", "i1l_let", "i1l_proj", "i1l_put",
  "idx_args_resolve", "if_clear", "if_find", "if_put", "ifenv_push_all", "ifenv_push_delta",
  "ifenv_push_tables", "ik_copy", "il_app", "il_bvar", "il_forall", "il_go", "il_lam", "il_let",
  "il_proj", "ilg_app", "ilg_forall", "ilg_go", "ilg_lam", "ilg_let", "ilg_proj", "ilm_clear",
  "ilm_find", "ilm_fit", "ilm_put", "ilp_clear", "ilp_find", "ilp_put", "ilpl_clear", "ilpl_find",
  "ilpl_put", "ilpls_clear", "ilpls_find", "ilpls_put", "imax_find", "imax_push", "in_clear",
  "in_find", "in_put", "ind_block_to_erec", "ind_copy_go", "ind_info_rec", "ind_params_ok",
  "ind_rec_copy", "infer", "infer_app", "infer_app_io", "infer_body", "infer_body_io",
  "infer_const", "infer_forall", "infer_forall_io", "infer_io", "infer_lam", "infer_lam_io",
  "infer_lam_result", "infer_lams", "infer_lams_leaf", "infer_let", "infer_lit", "infer_pis",
  "infer_pis_leaf", "infer_proj", "infer_proj_at", "infer_spine", "infer_spine_arg",
  "infer_spine_io", "infer_type_core", "inst1", "inst_app", "inst_entry", "inst_forall", "inst_go",
  "inst_lam", "inst_let", "inst_list", "inst_lp", "inst_lp_core", "inst_lp_fast", "inst_pis_with",
  "inst_proj", "inst_spine", "inst_spine_pins", "install_basis_decl", "instantiate1_fast",
  "instantiate_lift_fast", "intern_app", "intern_bvar", "intern_const", "intern_forall",
  "intern_fvar", "intern_imax", "intern_lam", "intern_letE", "intern_lit", "intern_lit_bytes",
  "intern_ls", "intern_ls_iw", "intern_max", "intern_nanon", "intern_nnum", "intern_nstr",
  "intern_param", "intern_proj", "intern_sort", "intern_succ", "intern_zero", "io_clear", "io_find",
  "io_neutral", "io_put", "iota_bvars", "iota_case3_at", "iota_certs_full", "iota_certs_full_aux",
  "iota_certs_full_check", "iota_certs_full_flush", "iota_certs_full_forall",
  "iota_certs_full_parts", "iota_frame", "iota_index_ok", "iota_no_cert", "iota_params_at",
  "iota_parts_at", "iota_parts_at_body", "iota_parts_of_at", "iota_parts_rel", "iota_read_major",
  "iota_rec_at", "iota_rec_cmp", "iota_rec_fam", "iota_rec_fire", "iota_rec_fire2",
  "iota_rec_major", "iota_rec_of", "iota_rec_spine", "iota_rec_vck", "is_def_eq_core",
  "is_eager_reduce", "is_minor_at", "is_nat_succ_app", "is_nat_zero", "is_proof_fast",
  "is_prop_type", "is_valid_utf8_ty_ok", "iw_alloc", "iw_copy", "iw_pool", "iw_to_spn", "kara_mid",
  "kara_prods", "kara_sum", "keys_ok", "keys_push", "keys_push_iw", "lam_body", "lam_find",
  "lam_proj", "lam_push", "lams_upto", "large_elim_flag_ok", "lazy_delta_proj_reduction", "lazy_delta_reduction",
  "lazy_delta_step", "lazy_fold_ok", "lazy_iter", "lazy_nat", "ldpr_exit", "lds_both", "lds_left",
  "lds_right", "lds_same", "lds_unfold2", "leaf_guard", "leaf_mem", "letE_find", "letE_push",
  "lf_clear", "lf_find", "lf_put", "lh_contains", "lh_mk", "lh_push", "lift_app", "lift_entry",
  "lift_field_doms", "lift_forall", "lift_go", "lift_idx_args", "lift_lam", "lift_let", "lift_proj",
  "limb_push", "limbs_eq", "list_ann_eq", "list_char_ty", "list_cons_ty_ok", "list_lvl_eq",
  "list_nil_ty_ok", "list_ty_ok", "list_u8_ty", "lit_cert_guard", "lit_eq", "lit_find",
  "lit_find_bytes", "lit_guard_has", "lit_hash", "lit_k", "lit_match", "lit_match_bytes",
  "lit_name_at", "lit_nat_sized", "lit_proj", "lit_push", "lit_push_bytes", "lit_shape_ok",
  "lit_to_ctor_if_nat", "lits_stored", "loose_bvars_bounded_fast", "lp_app", "lp_forall", "lp_fvar",
  "lp_go", "lp_lam", "lp_let", "lp_let_tail", "lp_lookup", "lp_proj", "lp_rb_let", "lp_substl",
  "lq_clear", "lq_find", "lq_put", "ls_find", "ls_match", "ls_node", "ls_push", "lsb_clear",
  "lsb_find", "lsb_go", "lsb_node", "lsb_put", "lsq_clear", "lsq_find", "lsq_put", "lv_always_zero",
  "lv_apd", "lv_eq", "lv_equiv", "lv_equivs", "lv_intern", "lg_add_guard", "lg_has", "lg_sub",
  "lg_sub_cons", "pc_all", "pc_any", "pc_le", "lv_leq_top", "lv_lookup", "lv_mem", "lv_never",
  "lv_node", "lv_nz", "lv_spw", "lv_sub_int", "lv_zero", "lv_zero_where_zero", "lvl_eq", "lvl_eq_c",
  "lvl_eq_rec", "lvls_eq", "lvls_eq_c", "lvls_eq_rec", "m2c_arms", "m2c_check", "m2c_const_view",
  "m2c_ctor", "m2c_eta", "m2c_eta2", "m2c_head", "m2c_k", "m2c_k2", "m2c_pre", "ma_clear",
  "ma_find", "ma_put", "major_is_proof", "major_to_ctor", "major_to_ctor_rescue",
  "majors_flags_check", "matches_pin", "max_find", "max_push", "member_ctors_copy",
  "member_field_copy", "member_flags_check", "member_idx_at", "member_names_copy",
  "member_never_zero", "members_flags_check", "memo_get", "memo_push", "mentions_any_const",
  "mentions_any_go", "mentions_any_node", "minors_from", "mk_app", "mk_app_n", "mk_app_n_f",
  "mk_app_n_from", "mk_forall", "mk_lam", "mk_let", "mk_proj", "mk_target_major", "mul_row",
  "mul_win", "mul_zeros", "n_idxs_copy", "name_auto_param", "name_missing", "name_opt_param",
  "name_out_param", "name_rec", "name_rec_i", "name_semi_out_param", "names_stored", "nanon_find",
  "nanon_push", "nat_add", "nat_add_lit", "nat_ap1", "nat_ap2", "nat_beq_lit", "nat_bin_op_of_name",
  "nat_bin_op_result", "nat_ble_lit", "nat_cmp", "nat_div_lit", "nat_div_mod_names", "nat_divmod",
  "nat_eq_be", "nat_eq_bl", "nat_eq_ctx", "nat_eq_disp", "nat_eq_list2", "nat_eq_list3",
  "nat_eq_list4", "nat_eq_mu", "nat_eq_po", "nat_eq_pr", "nat_eq_un", "nat_gcd", "nat_gcd_lit",
  "nat_ind_at_cv", "nat_ind_ok", "nat_land", "nat_land_lit", "nat_lit_supported", "nat_lit_to_ctor",
  "nat_lor", "nat_lor_lit", "nat_mod_lit", "nat_mul", "nat_mul_lit", "nat_one", "nat_op_bool_ctors",
  "nat_op_cod", "nat_op_deps", "nat_op_deps_stored", "nat_op_equations", "nat_op_guard",
  "nat_op_name", "nat_op_names", "nat_op_pins", "nat_op_pins_a", "nat_op_pins_b", "nat_op_pins_c",
  "nat_op_stored_ok", "nat_op_ty_pinned", "nat_pow", "nat_pow_lit", "nat_pred", "nat_pred_lit",
  "nat_shl", "nat_shl_lit", "nat_shr", "nat_shr_lit", "nat_size_refused", "nat_sub", "nat_sub_lit",
  "nat_succ_at_cv", "nat_succ_lit", "nat_succ_ok", "nat_trim", "nat_var", "nat_xor", "nat_xor_lit",
  "nat_zero_at_cv", "nat_zero_ok", "nest_accept_group", "nest_block_of", "nest_canon_crest",
  "nest_canon_sub", "nest_cont", "nest_cont_checks", "nest_cont_key", "nest_cont_new",
  "nest_cont_new_active", "nest_cont_new_finish", "nest_cont_params_closed", "nest_container",
  "nest_container_ctors", "nest_container_ctors_go", "nest_crest", "nest_ctor_entry",
  "nest_ctor_entry_strip", "nest_ctor_nf", "nest_ctors", "nest_ctors_crest", "nest_ctors_one",
  "nest_ctors_res_ok", "nest_ctors_u4", "nest_ctors_walk", "nest_ctx_hi_at", "nest_ctx_root_holes",
  "nest_ctx_root_holes_go", "nest_ds_closed", "nest_ds_closed_go", "nest_field_kind_flat",
  "nest_fields", "nest_frame", "nest_frame_grp", "nest_frame_holes", "nest_frame_mates",
  "nest_frame_mates_go", "nest_frame_sorts", "nest_group_ctors", "nest_grow_group", "nest_hole_at",
  "nest_hole_img", "nest_hole_img_ds", "nest_hole_img_ds_go", "nest_hole_img_frame",
  "nest_hole_img_root", "nest_holes", "nest_holes_go", "nest_inst_type", "nest_inst_type_ty",
  "nest_key_eq", "nest_key_map", "nest_keys_contains", "nest_kinds_flat", "nest_kinds_flat_inner",
  "nest_kinds_flat_mid", "nest_occ", "nest_occ_any", "nest_occ_go", "nest_occ_node",
  "nest_out_kinds", "nest_phs", "nest_phs_go", "nest_pos", "nest_pos_app", "nest_pos_bind",
  "nest_pos_fvar", "nest_pos_hole_kind", "nest_res_head", "nest_root", "nest_root_canon",
  "nest_seed_of", "nest_seed_of_go", "nest_seeds", "nest_seeds_fuel", "nest_uniform",
  "nest_uniform_cs", "nest_uniform_ok", "nest_walk_stack", "nnum_find", "nnum_push", "no_clear",
  "no_find", "no_put", "not_proof_fast", "nstr_find", "nstr_match", "nstr_push", "num_ctors_of",
  "of_ba", "of_list_bytes_eq", "of_list_cert_stmts", "of_list_cert_stmts_at", "of_list_ctx",
  "of_list_ctx_rest", "of_list_env_ok", "of_list_gate_has", "of_list_on", "of_list_pin_guard",
  "of_list_pin_guard_go", "of_list_proofs_at", "of_list_proofs_of", "of_list_step",
  "of_list_step_tys", "of_list_steps", "of_list_steps_go", "of_list_type_pins_of",
  "of_reduce_ax_ok", "of_reduce_op", "of_reduce_pin_a", "opa_go", "open_pis_at_fvars",
  "open_pis_at_fvars_f", "opf_go", "or_n", "param_find", "param_levels", "param_levels_go",
  "param_push", "params_ann_eq", "peel_pis", "peel_pis_w", "ph_app", "pi_binders",
  "pi_doms_mention_any", "pi_doms_occ", "pi_residual", "pi_result", "pi_result_f",
  "pi_sort_tele_len", "pi_tele", "pin_agrees", "pin_at", "pin_copies_ok", "pin_copy_ok",
  "pin_found", "pin_link_go", "pin_link_ok", "pin_list_ok", "pin_range_has", "pin_word",
  "pool_copy", "pool_room", "pow_nat", "pow_refused", "prepare_major", "prepare_major_proof",
  "prepare_major_whnf", "proj_cert", "proj_find", "proj_guard_fast", "proj_guard_row",
  "proj_guard_rows", "proj_guard_rows_at", "proj_guard_rows_go", "proj_guard_sort",
  "proj_members_from", "proj_push", "proj_table_ok", "proj_type_at", "proof_irrel",
  "proof_irrel_half", "proof_pw", "prop_irrel", "ptr_list_names", "ptr_names_copy", "quick_binders",
  "quick_defeq", "quick_sort", "quot_at", "quot_form_ok", "quot_lifted", "quot_pin", "quot_pin_hit",
  "quot_pin_hit_at", "quot_pin_of", "quot_preds_ok", "quot_stored_lifted", "ra_clear", "ra_find",
  "ra_put", "range_rec", "raw_nat_lit", "raw_table", "rci_block", "rci_block_to", "rci_caps",
  "rci_ci", "rci_cv", "rci_fresh", "rci_lvls_to", "rci_name_sl", "rci_names_to", "rci_rule",
  "rci_rules_to", "rci_slot", "read_block", "read_block_at", "read_block_shape", "rec2", "rec3",
  "rec4", "rec5", "rec6", "rec7", "rec_doms_at", "rec_eta_cert", "rec_eta_partial", "rec_eta_tele",
  "rec_fire", "rec_fire_args", "rec_fire_level_count", "rec_fire_levels", "rec_info_rec",
  "rec_k_expected", "rec_major_eta", "rec_reads", "rec_target_of", "rec_ty_check", "rec_ty_opened",
  "recs_read", "reduce_cert_var", "reduce_decl_pin", "reduce_elem_ok", "reduce_member",
  "reduce_members", "reduce_nat", "reduce_nat_ap", "reduce_nat_byte_get", "reduce_nat_byte_size",
  "reduce_nat_head", "reduce_nat_k", "reduce_nat_op", "reduce_nat_succ", "reduce_op_cv_a",
  "reduce_pin_guard", "reduce_proj_arg", "reduce_proj_core", "reduce_proj_fire", "reduce_proj_head",
  "reduce_stored_ok", "reduced_former", "replace_apps", "replace_apps_go", "replace_apps_node",
  "replace_fvars", "replace_fvars_go", "replace_fvars_node", "reserved_contains", "reserved_from",
  "reserved_rec_bool", "reserved_rec_name", "residual_pw", "rf_bank_enter", "rf_bank_leave",
  "rf_clear", "rf_find", "rf_put", "rom_basis_decls", "rom_ci", "rom_cv", "rom_ex_leaf_c",
  "rom_ex_one_c", "rom_ex_ref_c", "rom_ex_two_c", "rom_expr_c", "rom_expr_pin", "rom_exprs_to_c",
  "rom_level_c", "rom_levels_c", "rom_lit", "rom_lvls_go_c", "rom_name_c", "rom_pin_sets",
  "rom_put_c", "rom_quot_lifted", "rom_u64_c", "rr_clear", "rr_find", "rr_put", "rset_clear",
  "rset_find", "rset_put", "rule_agree", "rule_binds", "rule_body_at", "rule_eq_a", "rule_eq_b",
  "rule_eq_but_rhs", "rule_out_all", "rule_reads", "rules_at_lps_go", "rules_eq", "rules_link_ok",
  "rules_never_zero", "rules_read", "rules_refire", "same_const_heads", "shift_left_refused",
  "shl_n", "shr_n", "size_bytes", "sl_all_in", "sl_append", "sl_cons", "sl_contains", "sl_eq",
  "sl_find", "sl_get", "sl_getd", "sl_memo", "sl_new1", "sl_nodup", "sl_set_eq", "sl_snoc",
  "sle_go", "slp_go", "sls_go", "sls_memo", "sort_find", "sort_push", "spine_cmp", "spine_head",
  "spn_get", "spn_ls", "spn_pool", "spn_push", "spn_to_er", "spn_to_iw", "stack_cover",
  "std_ax_family", "std_axiom_ok", "stk_pool", "stk_push", "stmt1", "stmt4", "str_cert_applied",
  "str_cert_env_guard", "str_cert_env_names", "str_cert_steps", "str_cert_stmts", "str_cons_spine",
  "str_ctor_pre", "str_cv", "str_gate_after", "str_gate_before", "str_gate_ok", "str_lit_ctor",
  "str_ls1", "str_of_list_expand", "str_param_sort", "str_pin_guard", "str_pin_guard_go",
  "str_table_ok", "str_utf8_char", "stream_closed", "stream_k_check", "stream_nested_bvars",
  "stream_nested_dom", "stream_nested_ok", "stream_nested_pins", "stream_rec_check",
  "stream_rec_compare", "stream_recs_check", "stream_rules_check", "stream_rules_shape",
  "string_of_byte_array_ty_ok", "string_of_list_ok", "string_ty_ok", "strip_lams", "strip_pis",
  "struct_ctor_resid_ok", "struct_elim_level", "struct_eta_cert", "struct_eta_cert_go",
  "struct_eta_cert_partial", "struct_eta_cert_tail", "struct_eta_cert_with", "struct_eta_cert_wtb",
  "struct_eta_expand", "struct_eta_full", "struct_eta_full_at", "struct_proj_arg_p",
  "struct_proj_bodies", "struct_proj_bodies_go", "struct_proj_ps", "struct_ps_at",
  "struct_ps_at_go", "struct_type_valued", "struct_unit_cert", "struct_unit_tail",
  "struct_used_later", "stuck_app", "stuck_app_cong", "stuck_irrel", "stuck_rest", "sub_1", "sub_n",
  "sub_row", "subst_const0", "subst_const0_list", "subst_const0_pairs", "subst_const_all",
  "subst_pw_at", "succ_find", "succ_push", "ta_clear", "ta_find", "ta_put", "target_abs",
  "target_abs_const", "target_abs_go", "target_abs_node", "target_canon_params",
  "target_class_match", "target_ctor_at", "target_ctors_of", "target_holes", "target_k53",
  "target_k53_args", "target_k53_heads", "target_k53_tele", "target_major_at",
  "target_major_default", "target_major_nfs", "target_major_of", "target_major_of_const",
  "target_major_of_member", "target_major_of_outside", "target_major_of_outside_closed",
  "target_major_of_outside_occ", "target_major_of_outside_tail", "target_major_pins",
  "target_outside_inst", "target_params_def_eq", "target_params_def_eq_step", "target_pi_doms_with",
  "target_pin_tys", "target_rec_pins", "target_rec_pins_names", "target_rec_pins_split",
  "tbl_base_get", "tbl_own_get", "tbl_own_set", "tele_applied", "trust_compiler_ok",
  "try_unfold_proj_app", "type_pin_guard", "type_pin_stored", "type_pins_guard", "type_sort_pw",
  "ue_mentions_go", "uint8_of_nat_ty_ok", "uint8_ty_ok", "unfold_definition", "unfold_defn_at", "unfold_defn_body",
  "unfoldable_head", "unit_like_fields", "unit_like_loop", "unit_like_shape", "unit_like_shape_at",
  "unit_like_struct", "unresolved_consts_error", "unwrap_id_defs", "unwrap_step", "utf8_byte",
  "utf8_encode_stored", "utf8_geq", "utf8_leq", "utf8_range_bytes", "utf8_range_hyps",
  "utf8_ranges", "utf8_u", "value_guards", "view_ls", "view_ls_len", "wc_clear", "wc_find",
  "wc_put", "wh_clear", "wh_find", "wh_put", "whnf", "whnf_app", "whnf_app_iota", "whnf_core",
  "whnf_core_app", "whnf_core_app2", "whnf_core_lookup_at", "whnf_core_step", "whnf_core_step_proj",
  "whnf_core_store_chain", "whnf_core_store_cheap_keys", "whnf_core_store_keys", "whnf_loop",
  "whnf_step", "whnf_stuck", "whnf_telescope", "whnf_top", "whnf_walk_fuel", "wk_clear", "wk_find",
  "wk_put", "ws_clear", "ws_find", "ws_go", "ws_node", "ws_put", "wscoped_bfast", "xor_n",
  "zero_find", "zero_n", "zero_push", "drop_args", "fold_entry", "fold_go", "fold_app", "fold_lam",
  "fold_forall", "fold_let", "fold_proj", "prefix_node_b", "flat", "fl_succ", "fl_add1", "fl_union",
  "fl_ins", "fl_prune", "fl_const", "fl_above", "fl_drop", "fl_any_off", "fl_beq", "fl_to_level",
  "add_off", "equiv_nf", "is_simple", "norm_go", "nf_union", "nf_ins", "nf_key_is", "lg_eq",
  "nf_succ", "nf_add1", "nf_imax", "nf_conds", "cd_add", "cd_any_in", "cd_without", "nf_imax_go",
  "nf_extend", "lg_union", "lg_erase", "mm_find", "mm_put", "nf_min", "nf_undom", "nf_keyeq",
  "nf_all_in", "nf_has", "fl_le", "fl_any_le", "leq_nf", "simple_le", "sv_base", "sv_k"]

/-- `kdFns` as a tree of name codes. -/
names_tree kdTree : kdFns

theorem kd_mem (f : FnName) (h : (kdTree.find (nameCode f)).isSome = true) : f ∈ kdFns := by
  have := namesTree_spec kdTree.eq f
  rw [h] at this; exact of_decide_eq_true this.symm

/-- A step's arrays but the walks' memos. -/
def kdA : List TieredArray :=
  stepA.filter fun b => b ≠ (NDM : TieredArray) ∧ b ≠ (CSM : TieredArray)
/-- A step's `CTL` words but the walks' memo stamps. -/
def kdC : List Word := stepC.filter fun x => x ≠ 220 ∧ x ≠ 222

/-- The arrays of `kdA`, as a test. -/
def kdPa (b : TieredArray) : Bool :=
  stepPa b && b != (NDM : TieredArray) && b != (CSM : TieredArray)
/-- The `CTL` words of `kdC`, as a test. -/
def kdPc (x : Word) : Bool := stepPc x && x != 220 && x != 222

theorem kdPa_mem (b : TieredArray) (h : kdPa b = true) : b ∈ kdA := by
  simp only [kdPa, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  simp only [kdA, List.mem_filter, decide_eq_true_eq]
  exact ⟨stepPa_mem _ h.1.1, h.1.2, h.2⟩

theorem kdPc_mem (x : Word) (h : kdPc x = true) : x ∈ kdC := by
  simp only [kdPc, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  simp only [kdC, List.mem_filter, decide_eq_true_eq]
  exact ⟨stepPc_mem _ h.1.1, h.1.2, h.2⟩

/-- Every function of the checker passes `check_decl`'s kept-walks check. -/
prog_all checkerProg_kdChk : checkerProg (wsChk CTL kdPa kdPc kdTree)

/-- **`check_decl`'s closure keeps the walks' memos.** -/
theorem checkerProg_kdClosed : closedA checkerProg kdA kdC kdFns = true :=
  closedW_of_all kdTree.eq kdPa_mem kdPc_mem checkerProg_kdChk

/-! ## `justify_why`'s closure: a step's write set without the inductive memos -/

/-- The call closure of `justify_why` in `checkerProg`, a literal list (192 functions). -/
def jwFns : List FnName := [
  "app_find", "app_push", "b_eq", "base_row_get", "byte_op_has", "byte_op_reads", "caps_eq",
  "caps_eq_a", "caps_eq_b", "caps_eq_c", "ci_at_lps", "ci_eq", "ci_eq_rest", "cone_entry",
  "cone_go", "cone_push", "const_find", "const_push", "copy_of", "cs_clear", "cs_find", "cs_put",
  "cv_at_lps", "cv_eq", "cv_lps", "der_b", "e_view", "ek_copy", "entry_needs", "env_find",
  "env_row_get", "er_copy", "er_copy_er", "er_sl_at", "er_sl_eq", "er_to_iw", "erec_alloc",
  "erec_put", "find_table", "fire_levels_at", "forall_find", "forall_push", "fvar_find",
  "fvar_push", "hint_eq", "ilp_clear", "ilp_find", "ilp_put", "ilpl_clear", "ilpl_find",
  "ilpl_put", "ilpls_clear", "ilpls_find", "ilpls_put", "imax_find", "imax_push", "inst_lp",
  "inst_lp_core", "intern_app", "intern_const", "intern_forall", "intern_fvar", "intern_imax",
  "intern_lam", "intern_letE", "intern_ls", "intern_ls_iw", "intern_max", "intern_nstr",
  "intern_param", "intern_proj", "intern_sort", "intern_succ", "intern_zero", "is_stmt_kind",
  "iw_alloc", "iw_copy", "iw_pool", "justify_why", "keys_ok", "keys_push", "lam_find", "lam_push",
  "letE_find", "letE_push", "levels_renaming", "lh_mk", "limbs_eq", "lit_hash", "lit_needs",
  "lp_app", "lp_forall", "lp_fvar", "lp_go", "lp_lam", "lp_let", "lp_let_tail", "lp_lookup",
  "lp_proj", "lp_rb_let", "lp_substl", "ls_find", "ls_match", "ls_node", "ls_push", "lv_intern",
  "lv_node", "lv_sub_int", "mates_get", "max_find", "max_push", "mk_app", "mk_forall", "mk_lam",
  "mk_let", "mk_proj", "name_rec", "nat_op_deps", "nat_op_name", "nat_op_pins", "nat_op_pins_a",
  "nat_op_pins_b", "nat_op_pins_c", "nd_clear", "nd_find", "nd_put", "needs_const", "needs_expr",
  "needs_exprs", "needs_go", "needs_name", "needs_names", "needs_names_iw", "needs_reset",
  "needs_rule", "needs_rules", "needs_table", "nstr_find", "nstr_match", "nstr_push",
  "of_list_footprint", "of_list_gate_has", "param_find", "param_levels", "param_levels_go",
  "param_push", "pin_at", "pin_footprint", "pin_footprint_lits", "pin_footprint_nat",
  "pin_footprint_reduce", "pin_range_has", "pool_room", "proj_find", "proj_push", "raw_table",
  "rec_names", "refines", "reserved_contains", "reserved_from", "rule_eq_a", "rule_eq_b",
  "rule_eq_but_rhs", "rules_at_lps_go", "rules_eq", "same_statement", "sl_cons",
  "sl_contains", "sl_get", "sl_memo", "sl_nodup", "sle_go", "sls_go", "sls_memo", "sol_find",
  "sol_find_table", "sol_row_get", "sol_tbl_get", "sort_find", "sort_push", "spn_ls", "spn_pool",
  "spn_to_er", "str_footprint", "succ_find", "succ_push", "tbl_base_get", "tbl_beq_p", "tbl_eq",
  "tbl_own_get", "zero_find", "zero_push"]

/-- `jwFns` as a tree of name codes. -/
names_tree jwTree : jwFns

theorem jw_mem (f : FnName) (h : (jwTree.find (nameCode f)).isSome = true) : f ∈ jwFns := by
  have := namesTree_spec jwTree.eq f
  rw [h] at this; exact of_decide_eq_true this.symm

/-- A step's arrays but the inductive stage's memos. -/
def jwA : List TieredArray :=
  stepA.filter fun b => b ≠ ILFM ∧ b ≠ Stubs.CRM ∧ (b.arr < 201 ∨ 208 < b.arr)
/-- A step's `CTL` words but the inductive stage's memo words. -/
def jwC : List Word :=
  stepC.filter fun x => x.toNat ≠ 52 ∧ x.toNat ≠ 158 ∧ (x.toNat < 202 ∨ 219 < x.toNat)

/-- The arrays of `jwA`, as a test. -/
def jwPa (b : TieredArray) : Bool :=
  stepPa b && b != ILFM && b != Stubs.CRM && (decide (b.arr < 201) || decide (208 < b.arr))
/-- The `CTL` words of `jwC`, as a test. -/
def jwPc (x : Word) : Bool :=
  stepPc x && x.toNat != 52 && x.toNat != 158 && (decide (x.toNat < 202) || decide (219 < x.toNat))

theorem jwPa_mem (b : TieredArray) (h : jwPa b = true) : b ∈ jwA := by
  simp only [jwPa, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  simp only [jwA, List.mem_filter, decide_eq_true_eq]
  exact ⟨stepPa_mem _ h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem jwPc_mem (x : Word) (h : jwPc x = true) : x ∈ jwC := by
  simp only [jwPc, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at h
  simp only [jwC, List.mem_filter, decide_eq_true_eq]
  exact ⟨stepPc_mem _ h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- Every function of the checker passes `justify_why`'s kept-memos check. -/
prog_all checkerProg_jwChk : checkerProg (wsChk CTL jwPa jwPc jwTree)

/-- **`justify_why`'s closure keeps the inductive memos.** -/
theorem checkerProg_jwClosed : closedA checkerProg jwA jwC jwFns = true :=
  closedW_of_all jwTree.eq jwPa_mem jwPc_mem checkerProg_jwChk

/-! ## `CrsKeep` -/

section crs
variable (bs : List UInt8)

/-- **The memory `check_record_sol`'s route keeps, at the checker.** -/
theorem checkerProg_crsKeepPB : CrsKeep (Prog.subPB bs checkerProg) where
  calls f hf n vs m r m' h := by
    have hrun := L.Arena.run_of_callW h
    by_cases hj : f = "justify_why"
    · subst hj
      have hfr := (run_memFrame (closedW_subPB bs checkerProg_jwClosed) (jw_mem _ rfl) hrun).1
      refine ⟨hfr.mono (fun b hb => (List.mem_filter.mp hb).1)
          (fun x hx => (List.mem_filter.mp hx).1),
        fun hI => hI.frame hfr (fun b hb => ?_) (fun x hx => ?_), fun h => absurd rfl h⟩
      · simpa using (List.mem_filter.mp hb).2
      · simpa using (List.mem_filter.mp hx).2
    have hk : f ∈ kdFns ∧ f ∈ imFns := by
      simp only [crsCalls, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl
      · exact ⟨kd_mem _ rfl, im_mem _ rfl⟩
      · exact absurd rfl hj
      · exact ⟨kd_mem _ rfl, im_mem _ rfl⟩
      · exact ⟨kd_mem _ rfl, im_mem _ rfl⟩
      · exact ⟨kd_mem _ rfl, im_mem _ rfl⟩
    have hfr := (run_memFrame (closedW_subPB bs checkerProg_kdClosed) hk.1 hrun).1
    exact ⟨hfr.mono (fun b hb => (List.mem_filter.mp hb).1) (fun x hx => (List.mem_filter.mp hx).1),
      fun hI => callW_indMemos (checkerProg_indMemoPB bs) (checkerProg_indLeavesPB bs) hk.2 h hI,
      fun _ hW => hW.frame hfr (by simp [kdA]) (by simp [kdA]) (by simp [kdC]) (by simp [kdC])⟩
  cd n vs m r m' h hW := by
    have hfr := (run_memFrame (closedW_subPB bs checkerProg_kdClosed) (kd_mem _ rfl)
      (L.Arena.run_of_callW h)).1
    exact hW.frame hfr (by simp [kdA]) (by simp [kdA]) (by simp [kdC]) (by simp [kdC])

end crs

end L.Checker
