module

public import ConAgua.Arena.WhnfBase
public import ConAgua.Arena.Frame
public import ConAgua.Arena.ErecRd
import Std.Tactic.BVDecide.Normalize.BitVec

@[expose] public section

/-!
# The core leaves the record pool alone: a write set from the program text (lane `whnf3`)

The ι refinements read the environment's record pool `EREC` across calls of the knot and of the
iota callees (`ErecKept`, `ErecKeptInst`, `ErecKeptKnot`, `ErecKeptRec`: "a call of `f` leaves
`EREC` as it was"). Lane `whnf` assumed these (`sorry`). They are facts about the program text:
no function the core reaches stores into `EREC` (only the declaration loop and the inductive
stage do). `closedA p coreErecA coreErecC coreFns` (`Frame.lean`) says that every function of the
call-closed set `coreFns` stores only into arrays other than `EREC` (and into literal `CTL`
words); for the checker's program it is `by decide +kernel` (`ConAgua/Checker/CoreErec.lean`).
A census-tagged statement takes it as a program hypothesis, as it takes the lookups.

`coreFns` is the call closure in `L.Checker.checkerProg` of the core's entry points (the knot's
slots, the iota family, the projection lookups), a literal list, 422 functions. When a stub of the
closure gets L code that calls new functions, the decision fails until the list is regenerated:
`scripts/core_fns.py` (after `scripts/checker_prog.py`; `--check` says whether it is current).
-/

open Std.WP

namespace L.Arena

/-- Every word array but the record pool's two tiers (of `checkerWordArrays`). -/
def coreErecA : List TieredArray := checkerWordArrays.filter (fun a => a ≠ EREC ∧ a ≠ tier1 EREC)

/-- Every `CTL` word below 256. -/
def coreErecC : List Word :=
  ((List.range 256).filter (fun i => i ≠ 129 ∧ i ≠ 130)).map Nat.toUInt64

/-- The roots of `coreFns`. -/
def coreRoots : List FnName :=
  ["whnf", "whnf_core", "infer", "infer_io", "defeq", "iota_rec_at", "major_to_ctor", "major_to_ctor_rescue", "ctor_view", "prepare_major_whnf", "is_nat_succ_app",
   "prepare_major", "inst_lp", "inst_spine", "rec_fire_levels", "iota_case3_at", "lvls_eq_c",
   "rec_fire_args", "const_ty_at", "iota_certs_full", "proof_irrel", "defeq_list", "iota_index_ok", "find_proj"]

/-- The call closure of `coreRoots` in the checker's program. -/
def coreFns : List FnName := [
  "ab_clear", "ab_find", "ab_fvb", "ab_node", "ab_put", "abs_app", "abs_entry", "abs_forall",
  "abs_go", "abs_lam", "abs_let", "abs_proj", "add_1", "add_n", "add_off", "and_n", "app_count",
  "app_count_at", "app_fill", "app_fill_n", "app_find", "app_push", "ar_app", "ar_entry",
  "ar_forall", "ar_go", "ar_lam", "ar_let", "ar_node", "ar_proj", "arrow_consts", "base_row_get",
  "bb_go", "bb_memo", "bb_node", "beta_peel", "binder_dom", "binder_pair", "bm_clear", "bm_find",
  "bm_put", "bvar_b", "bvar_find", "bvar_push", "byte_lit_cons_spine", "byte_lit_data",
  "byte_lit_stored", "byte_table_ok", "cb_find", "cb_put", "cd_add", "cd_any_in", "cd_without",
  "char_of_nat_ok", "char_ty_ok", "check_guard_rows", "check_proj_guard", "const_body_at",
  "const_e", "const_e_zero", "const_find", "const_push", "const_ty_at", "const_val_at", "copy_n",
  "ct_find", "ct_put", "ctl_get", "ctor_family", "ctor_head_against", "ctor_target",
  "ctor_target_for", "ctor_view", "cv_find", "cv_put", "de_find", "de_put", "defeq", "defeq_arg",
  "defeq_binders", "defeq_binders_inner", "defeq_body", "defeq_domain", "defeq_e", "defeq_lazy",
  "defeq_list", "defeq_list_rev", "defeq_lst", "defeq_no_fvars", "defeq_offset", "defeq_proj_pair",
  "defeq_spine", "defeq_spine2", "defeq_stuck", "defeq_tail", "defn_lp_free_ty_is", "delta_quick",
  "der_b", "der_bv", "div_2by1", "div_add", "div_kstep", "div_mod1", "div_modk", "div_norm",
  "div_recip", "div_submul", "drop_args", "e_view", "eidx_copy_upto", "ek_copy", "ensure_sort",
  "env_find", "env_row_get", "equiv_nf", "er_sl_eq", "er_slice_eq", "erec_push", "eta_cert",
  "eta_cert_body", "eta_cert_ty", "eta_ctor_partial", "eta_ctor_partial_fam", "eta_ctor_shape",
  "eta_fab_args", "eta_projs", "eta_rescue_table", "expr_view_ok", "fab_scope_ok", "find_proj",
  "find_rule", "find_table", "fl_above", "fl_add1", "fl_any_off", "fl_beq", "fl_clear", "fl_const",
  "fl_drop", "fl_find", "fl_go", "fl_ins", "fl_node", "fl_prune", "fl_put", "fl_succ",
  "fl_to_level", "fl_union", "flat", "fm_clear", "fm_find", "fm_put", "fold_app", "fold_entry",
  "fold_forall", "fold_go", "fold_lam", "fold_let", "fold_proj", "forall_find", "forall_push",
  "former_never_zero", "former_never_zero_at", "former_res_sort", "former_sort_loop", "former_z",
  "fr_go", "fr_memo", "fr_node", "fvar_find", "fvar_push", "gcd_step", "get_app_args",
  "get_app_fn", "get_app_spine", "has_fvar", "has_loose_b_var_b_fast", "has_loose_b_var_b_go",
  "has_loose_b_var_b_ins", "has_loose_bvar_in", "has_loose_bvar_in_go", "hb_clear", "hb_find",
  "hb_put", "head_and_args", "head_beta", "head_hint", "head_is_proj", "head_proof_const",
  "head_proof_proj", "head_proof_pw", "head_type_const", "head_type_pw", "head_type_res",
  "hint_lt", "if_clear", "if_find", "if_put", "il_app", "il_bvar", "il_forall", "il_go", "il_lam",
  "il_let", "il_proj", "ilg_app", "ilg_forall", "ilg_go", "ilg_lam", "ilg_let", "ilg_proj",
  "ilm_clear", "ilm_find", "ilm_fit", "ilm_put", "ilp_clear", "ilp_find", "ilp_put", "ilpl_clear",
  "ilpl_find", "ilpl_put", "ilpls_clear", "ilpls_find", "ilpls_put", "imax_find", "imax_push",
  "in_find", "in_put", "infer", "infer_app", "infer_app_io", "infer_body", "infer_body_io",
  "infer_const", "infer_forall", "infer_forall_io", "infer_io", "infer_lam", "infer_lam_io",
  "infer_lam_result", "infer_lams", "infer_lams_leaf", "infer_let", "infer_lit", "infer_pis",
  "infer_pis_leaf", "infer_proj", "infer_proj_at", "infer_spine", "infer_spine_arg",
  "infer_spine_io", "inst1", "inst_app", "inst_entry", "inst_forall", "inst_go", "inst_lam",
  "inst_let", "inst_list", "inst_lp", "inst_lp_core", "inst_proj", "inst_spine", "inst_spine_pins",
  "intern_app", "intern_bvar", "intern_const", "intern_forall", "intern_fvar", "intern_imax",
  "intern_lam", "intern_letE", "intern_lit", "intern_lit_bytes", "intern_ls", "intern_max",
  "intern_param", "intern_proj", "intern_sort", "intern_succ", "intern_zero", "io_find",
  "io_neutral", "io_put", "iota_case3_at", "iota_certs_full", "iota_certs_full_aux",
  "iota_certs_full_check", "iota_certs_full_flush", "iota_certs_full_forall",
  "iota_certs_full_parts", "iota_index_ok", "iota_no_cert", "iota_rec_at", "iota_rec_cmp",
  "iota_rec_fam", "iota_rec_fire", "iota_rec_fire2", "iota_rec_major", "iota_rec_spine",
  "iota_rec_vck", "is_eager_reduce", "is_nat_succ_app", "is_nat_zero", "is_proof_fast",
  "is_prop_type", "is_simple", "kara_mid", "kara_prods", "kara_sum", "keys_ok", "keys_push",
  "lam_body", "lam_find", "lam_proj", "lam_push", "lams_upto", "lazy_delta_proj_reduction",
  "lazy_delta_reduction", "lazy_delta_step", "lazy_fold_ok", "lazy_iter", "lazy_nat", "ldpr_exit",
  "lds_both", "lds_left", "lds_right", "lds_same", "lds_unfold2", "leaf_guard", "leaf_mem",
  "letE_find", "letE_push", "lf_clear", "lf_find", "lf_put", "lg_add_guard", "lg_eq", "lg_erase",
  "lg_has", "lg_sub", "lg_sub_cons", "lg_union", "lh_contains", "lh_mk", "lh_push", "limb_push",
  "limbs_eq", "list_char_ty", "lit_eq", "lit_find", "lit_find_bytes", "lit_hash", "lit_match",
  "lit_match_bytes", "lit_nat_sized", "lit_proj", "lit_push", "lit_push_bytes",
  "lit_to_ctor_if_nat", "lits_stored", "loose_bvars_bounded_fast", "lp_app", "lp_forall",
  "lp_fvar", "lp_go", "lp_lam", "lp_let", "lp_let_tail", "lp_lookup", "lp_proj", "lp_rb_let",
  "lp_substl", "lq_find", "lq_put", "ls_find", "ls_match", "ls_node", "ls_push", "lsb_clear",
  "lsb_find", "lsb_go", "lsb_node", "lsb_put", "lsq_find", "lsq_put", "lv_always_zero", "lv_eq",
  "lv_equiv", "lv_equivs", "lv_intern", "lv_lookup", "lv_never", "lv_node", "lv_spw", "lv_sub_int",
  "lv_zero", "lv_zero_where_zero", "lvl_eq", "lvl_eq_c", "lvl_eq_rec", "lvls_eq", "lvls_eq_c",
  "lvls_eq_rec", "m2c_arms", "m2c_check", "m2c_const_view", "m2c_ctor", "m2c_eta", "m2c_eta2",
  "m2c_head", "m2c_k", "m2c_k2", "m2c_pre", "major_is_proof", "major_to_ctor",
  "major_to_ctor_rescue", "max_find", "max_push", "mk_app", "mk_app_n", "mk_app_n_from",
  "mk_forall", "mk_lam", "mk_let", "mk_proj", "mm_find", "mm_put", "mul_row", "mul_win",
  "mul_zeros", "nat_add", "nat_add_lit", "nat_beq_lit", "nat_bin_op_of_name", "nat_bin_op_result",
  "nat_ble_lit", "nat_cmp", "nat_div_lit", "nat_divmod", "nat_gcd", "nat_gcd_lit", "nat_land",
  "nat_land_lit", "nat_lit_to_ctor", "nat_lor", "nat_lor_lit", "nat_mod_lit", "nat_mul",
  "nat_mul_lit", "nat_pow", "nat_pow_lit", "nat_pred", "nat_pred_lit", "nat_shl", "nat_shl_lit",
  "nat_shr", "nat_shr_lit", "nat_size_refused", "nat_sub", "nat_sub_lit", "nat_succ_lit",
  "nat_trim", "nat_xor", "nat_xor_lit", "nf_add1", "nf_all_in", "nf_conds", "nf_extend", "nf_has",
  "nf_imax", "nf_imax_go", "nf_ins", "nf_key_is", "nf_keyeq", "nf_min", "nf_succ", "nf_undom",
  "nf_union", "norm_go", "not_proof_fast", "of_list_on", "opf_go", "or_n", "param_find",
  "param_push", "pc_le", "peel_pis", "peel_pis_w", "pi_residual", "pi_result", "pin_at",
  "pin_word", "pow_nat", "pow_refused", "prefix_node_b", "prepare_major", "prepare_major_proof",
  "prepare_major_whnf", "proj_cert", "proj_find", "proj_guard_fast", "proj_guard_row",
  "proj_guard_rows", "proj_guard_rows_at", "proj_guard_rows_go", "proj_guard_sort", "proj_push",
  "proj_table_ok", "proj_type_at", "proof_irrel", "proof_irrel_half", "proof_pw", "prop_irrel",
  "quick_binders", "quick_defeq", "quick_sort", "raw_nat_lit", "raw_table", "rec_eta_cert",
  "rec_eta_partial", "rec_eta_tele", "rec_fire_args", "rec_fire_level_count", "rec_fire_levels",
  "rec_major_eta", "reduce_nat", "reduce_nat_ap", "reduce_nat_byte_get", "reduce_nat_byte_size",
  "reduce_nat_head", "reduce_nat_k", "reduce_nat_op", "reduce_nat_succ", "reduce_proj_arg",
  "reduce_proj_core", "reduce_proj_fire", "reduce_proj_head", "residual_pw", "rom_lit", "rr_find",
  "rr_put", "rule_body_at", "rules_never_zero", "same_const_heads", "shift_left_refused", "shl_n",
  "shr_n", "size_bytes", "sl_memo", "sle_go", "slp_go", "sls_go", "sls_memo", "sort_find",
  "sort_push", "spine_cmp", "spine_head", "spn_get", "spn_ls", "spn_pool", "spn_push",
  "stack_cover", "str_cons_spine", "str_ctor_pre", "str_cv", "str_lit_ctor", "str_ls1",
  "str_of_list_expand", "str_table_ok", "str_utf8_char", "string_of_list_ok", "struct_eta_cert",
  "struct_eta_cert_go", "struct_eta_cert_partial", "struct_eta_cert_tail", "struct_eta_cert_with",
  "struct_eta_cert_wtb", "struct_eta_expand", "struct_eta_full", "struct_eta_full_at",
  "struct_unit_cert", "struct_unit_tail", "stuck_app", "stuck_app_cong", "stuck_irrel",
  "stuck_rest", "sub_1", "sub_n", "sub_row", "subst_pw_at", "succ_find", "succ_push",
  "tbl_base_get", "tbl_own_get", "try_unfold_proj_app", "type_sort_pw", "unfold_definition",
  "unfold_defn_at", "unfold_defn_body", "unfoldable_head", "unit_like_fields", "unit_like_loop",
  "unit_like_shape", "unit_like_shape_at", "unit_like_struct", "unwrap_id_defs", "unwrap_step",
  "wc_find", "wc_put", "wh_find", "wh_put", "whnf", "whnf_app", "whnf_app_iota", "whnf_core",
  "whnf_core_app", "whnf_core_app2", "whnf_core_lookup_at", "whnf_core_step",
  "whnf_core_step_proj", "whnf_core_store_chain", "whnf_core_store_cheap_keys",
  "whnf_core_store_keys", "whnf_loop", "whnf_step", "whnf_stuck", "wk_find", "wk_put", "ws_clear",
  "ws_find", "ws_go", "ws_node", "ws_put", "wscoped_bfast", "xor_n", "zero_find", "zero_n",
  "zero_push"]

theorem run_of_callW {p : Prog} {n : Nat} {f : FnName} {vs : List Word} {m : Mem} {r : List Word}
    {m' : Mem} (h : callW p n f vs m = some (r, m')) : run p n f vs m = .ok (r, m') := by
  simp only [callW] at h
  simp only [run]
  cases hr : (invoke p (exec p n) f vs).run { mem := m, loc := Locals.init [] } with
  | error e => rw [hr] at h; cases h
  | ok q => rw [hr] at h; simp only [Option.some.injEq] at h; simp [Except.map, h]

/-- **A call of a core function keeps `EREC`**, given the core's write set. -/
theorem callW_erec_closed {p : Prog} (hcl : closedA p coreErecA coreErecC coreFns = true)
    {f : FnName} (hf : f ∈ coreFns) {n : Nat} {vs : List Word} {m : Mem} {r : List Word} {m' : Mem}
    (h : callW p n f vs m = some (r, m')) : m'.arr64 EREC = m.arr64 EREC :=
  (run_memFrame hcl hf (run_of_callW h)).1.1 EREC (by simp [coreErecA]) (by decide)

/-- **A call of a core function keeps both record tiers and their tops** (`CTL` 129/130): the
tagged reads (`erRd`) and the decoder's view (`erecP`) are the same after it. -/
theorem callW_erec_closedT {p : Prog} (hcl : closedA p coreErecA coreErecC coreFns = true)
    {f : FnName} (hf : f ∈ coreFns) {n : Nat} {vs : List Word} {m : Mem} {r : List Word} {m' : Mem}
    (h : callW p n f vs m = some (r, m')) :
    m'.arr64 EREC = m.arr64 EREC ∧ m'.arr64 (tier1 EREC) = m.arr64 (tier1 EREC) ∧
      erRd m' = erRd m ∧ erecP m' = erecP m := by
  have hF := (run_memFrame hcl hf (run_of_callW h)).1
  have hA : (EREC : TieredArray) ∉ coreErecA := by simp [coreErecA]
  have hA1 : tier1 EREC ∉ coreErecA := by simp [coreErecA]
  exact ⟨hF.arr _ hA (by decide), hF.arr _ hA1 (by decide), erRd_frame hF hA hA1,
    erecP_frame hF hA hA1 (by decide) (by decide)⟩

end L.Arena
