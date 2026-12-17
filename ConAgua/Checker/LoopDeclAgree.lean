module

import ConAgua.Checker.LoopProgTac
public import ConAgua.Arena.DeclStepGo
meta import ConAgua.Checker.LoopProgTac
meta import ConAgua.Arena.DeclStepGo
public import ConAgua.Checker.Prog

@[expose] public section

/-!
# The declaration texts' agreement halves for the checker's program (lane `loopt2`)

`checkerProg` agrees with the texts (`cvgProg`, `ivProg`, `armText`) on their functions but
`openFns`: one lookup each (`lk_agree`: `checkerProg`'s by `chk_lk`), in chunks of twelve (split from `LoopDecl.lean` to keep each
module's elaboration small). With `LoopDecl.lean`'s write sets: `CvgProg checkerProg`,
`IvProg checkerProg`, `ArmProg checkerProg`.
-/

namespace L.Checker

open L.Arena L.Ind

/-! ## The texts' agreement halves

`checkerProg` agrees with the texts on their functions but `openFns`: one lookup each
(`lk_agree`: `checkerProg`'s by `chk_lk`, the text's by `rfl`), in chunks. -/

/-- `cvgFns` but `openFns`, part 0. -/
def cvgOwn0 : List FnName :=
  ["iw_reset", "pin_word", "lvl_eq_c", "lq_find", "lvl_eq_rec", "lvl_eq", "lv_equiv", "lv_eq",
   "lv_node", "lh_mk"]

set_option maxRecDepth 100000 in
theorem checkerProg_cvgOwn0 : ∀ f ∈ cvgOwn0, checkerProg.lookup f = cvgProg.lookup f :=
  List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- `cvgFns` but `openFns`, part 1. -/
def cvgOwn1 : List FnName :=
  ["lg_add_guard", "lg_has", "lg_sub", "lg_sub_cons", "pc_le", "flat", "fl_succ", "fl_add1",
   "fl_union", "fl_ins", "fl_prune", "fl_const"]

set_option maxRecDepth 100000 in
theorem checkerProg_cvgOwn1 : ∀ f ∈ cvgOwn1, checkerProg.lookup f = cvgProg.lookup f :=
  List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- `cvgFns` but `openFns`, part 3. -/
def cvgOwn3 : List FnName :=
  ["fl_above", "fl_drop", "fl_any_off", "fl_beq", "fl_to_level", "add_off", "equiv_nf",
   "lv_always_zero", "lv_zero", "lh_push", "is_simple", "norm_go"]

set_option maxRecDepth 100000 in
theorem checkerProg_cvgOwn3 : ∀ f ∈ cvgOwn3, checkerProg.lookup f = cvgProg.lookup f :=
  List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- `cvgFns` but `openFns`, part 4. -/
def cvgOwn4 : List FnName :=
  ["nf_union", "nf_ins", "nf_key_is", "lg_eq", "nf_succ", "nf_add1", "nf_imax", "nf_conds",
   "cd_add", "cd_any_in", "cd_without", "nf_imax_go"]

set_option maxRecDepth 100000 in
theorem checkerProg_cvgOwn4 : ∀ f ∈ cvgOwn4, checkerProg.lookup f = cvgProg.lookup f :=
  List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- `cvgFns` but `openFns`, part 5. -/
def cvgOwn5 : List FnName :=
  ["nf_extend", "lg_union", "lg_erase", "mm_find", "mm_put", "nf_min", "nf_undom", "nf_keyeq",
   "nf_all_in", "nf_has"]

set_option maxRecDepth 100000 in
theorem checkerProg_cvgOwn5 : ∀ f ∈ cvgOwn5, checkerProg.lookup f = cvgProg.lookup f :=
  List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- `cvgFns` but `openFns`, part 2. -/
def cvgOwn2 : List FnName :=
  ["lq_put", "cv_lps", "er_to_iw", "iw_alloc", "er_copy"]

set_option maxRecDepth 100000 in
theorem checkerProg_cvgOwn2 : ∀ f ∈ cvgOwn2, checkerProg.lookup f = cvgProg.lookup f :=
  List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
theorem cvgOwn_of : ∀ f ∈ cvgFns, f ∉ openFns →
    f ∈ cvgOwn0 ++ (cvgOwn1 ++ (cvgOwn2 ++ (cvgOwn3 ++ (cvgOwn4 ++ cvgOwn5)))) := by
  decide +kernel

theorem checkerProg_cvgAgree : ∀ f ∈ cvgFns, f ∉ openFns → checkerProg.lookup f = cvgProg.lookup f :=
  fun f hf ho => (List.mem_append.1 (cvgOwn_of f hf ho)).elim (checkerProg_cvgOwn0 f) fun h =>
    (List.mem_append.1 h).elim (checkerProg_cvgOwn1 f) fun h =>
    (List.mem_append.1 h).elim (checkerProg_cvgOwn2 f) fun h =>
    (List.mem_append.1 h).elim (checkerProg_cvgOwn3 f) fun h =>
    (List.mem_append.1 h).elim (checkerProg_cvgOwn4 f) fun h =>
    checkerProg_cvgOwn5 f h

/-- `ivFns` but `openFns`, part 0. -/
def ivOwn0 : List FnName :=
  ["erec_ci", "erec_alloc", "dlp_copy", "env_find",
   "env_row_get", "reserved_contains", "reserved_from", "cv_lps", "er_to_iw"]

set_option maxRecDepth 100000 in
theorem checkerProg_ivOwn0 : ∀ f ∈ ivOwn0, checkerProg.lookup f = ivProg.lookup f :=
  List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- `ivFns` but `openFns`, part 1. -/
def ivOwn1 : List FnName :=
  ["iw_alloc", "er_copy", "sl_nodup", "sl_contains", "env_push",
   "env_row_set", "erec_put", "base_row_get", "lit_name_at", "lits_stored", "env_set_flags"]

set_option maxRecDepth 100000 in
theorem checkerProg_ivOwn1 : ∀ f ∈ ivOwn1, checkerProg.lookup f = ivProg.lookup f :=
  List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), List.forall_mem_cons.2 ⟨lk_agree rfl (by chk_lk), fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxRecDepth 100000 in
theorem ivOwn_of : ∀ f ∈ ivFns, f ∉ openFns →
    f ∈ ivOwn0 ++ ivOwn1 := by
  decide +kernel

theorem checkerProg_ivAgree : ∀ f ∈ ivFns, f ∉ openFns → checkerProg.lookup f = ivProg.lookup f :=
  fun f hf ho => (List.mem_append.1 (ivOwn_of f hf ho)).elim (checkerProg_ivOwn0 f) (checkerProg_ivOwn1 f)

end L.Checker
