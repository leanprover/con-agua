module

public import ConAgua.Front.IndApplySpec
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
public import Std.Tactic.BVDecide.Normalize.Prop
import Std.WP.Tactic
import Std.WP.Triple.SpecLemmas
import ConAgua.L.ModelGen
import all ConAgua.Front.IndApply
public import ConAgua.Front.DeclCvRef
import ConAgua.Checker.NoVerdictTree

@[expose] public section

/-!
# The apply step of an `inductive` line: word models and specs, II (`installIndD`'s side)

The models of the install functions (`IndApply.lean`): the constant records are allocated in
`DLP`'s pool (`allocW m DLP`, `dind_alloc` is `ifl_alloc`'s code on `DIND = DLP`), a constant's
common data read by `decl_cv` (`declCvE`: name, type, universe parameters by `lp_put`), the block
pushed by `decl_push` (`pushW`).
-/

set_option experimental.vcgen true

open Std.WP
open scoped Lean.Order
open L.Arena

namespace L.Front.Ind

/-- Every install function, at its name in `p`. -/
structure IndInstallLookups (p : Prog) : Prop where
  dind_alloc : p.lookup "dind_alloc" = some dindAlloc
  ind_cv : p.lookup "ind_cv" = some indCv
  ind_caps : p.lookup "ind_caps" = some indCaps
  parse_rule_d : p.lookup "parse_rule_d" = some parseRuleD
  ind_rules_go : p.lookup "ind_rules_go" = some indRulesGo
  ind_rules : p.lookup "ind_rules" = some indRules
  ind_type : p.lookup "ind_type" = some indType
  ind_ctor : p.lookup "ind_ctor" = some indCtor
  ind_rec : p.lookup "ind_rec" = some indRec
  inst_types : p.lookup "inst_types" = some instTypes
  inst_ctors : p.lookup "inst_ctors" = some instCtors
  inst_recs : p.lookup "inst_recs" = some instRecs
  install_ind_d : p.lookup "install_ind_d" = some installIndD

/-! ## Models -/

/-- The constant value's fields at `q` (`RecLayout/CV.lean`; the name at offset 0 is word `q`). -/
def cvM (m : Mem) (q n o l t : Word) : Mem :=
  (((m.set64 DLP q n).set64 DLP (q + CV.lpsOff) (o + 1)).set64 DLP (q + CV.lpsLen) l).set64 DLP
    (q + CV.type) t

/-- **The model of `ind_caps(q, f)`**: the flags word `f`, every other field of the capabilities
`0`. -/
def capsM (m : Mem) (q f : Word) : Mem :=
  ((((((((m.set64 DLP (q + Caps.eta) 0).set64 DLP (q + Caps.nIdx) 0).set64 DLP (q + Caps.neverZero) 0
    ).set64 DLP (q + Caps.allOff) 0).set64 DLP (q + Caps.allLen) 0).set64 DLP (q + Caps.nparams) 0
    ).set64 DLP (q + Caps.ctorsOff) 0).set64 DLP (q + Caps.ctorsLen) 0).set64 DLP (q + Caps.flags) f

/-- A rule's live fields at `q` (`RecLayout/Rule.lean`; the constructor at offset 0 is word `q`):
a `plain` fire, no levels, no pins. -/
def ruleM (m : Mem) (q n nf e : Word) : Mem :=
  ((((((((m.set64 DLP q n).set64 DLP (q + Rule.nfields) nf).set64 DLP (q + Rule.fire) 0)
    |>.set64 DLP (q + Rule.lvlsOff) 0).set64 DLP (q + Rule.lvlsLen) 0).set64 DLP (q + Rule.pinsOff) 0)
    |>.set64 DLP (q + Rule.pinsLen) 0).set64 DLP (q + Rule.rhs) e)

/-- A `recInfo` record's own fields at `q` (after the constant value; `RecLayout/CI.lean`). -/
def recTailM (m : Mem) (q r lo ln : Word) : Mem :=
  ((((m.set64 DLP (q + CI.recMajor) (rdW (m.arr64 IFR) (r + 8) + rdW (m.arr64 IFR) (r + 7) +
      rdW (m.arr64 IFR) (r + 6) + rdW (m.arr64 IFR) (r + 5))).set64 DLP (q + CI.recPrefix)
      (rdW (m.arr64 IFR) (r + 8) + rdW (m.arr64 IFR) (r + 7) + rdW (m.arr64 IFR) (r + 6))).set64
    DLP (q + CI.recRulesOff) lo).set64 DLP (q + CI.recRulesLen) ln).set64 DLP (q + CI.recIsK)
    (rdW (m.arr64 IFR) (r + 4))

/-! ## Specs -/

section specs
variable (p : Prog) (hL : IndApplyLookups p) (hI : IndInstallLookups p) (b : Array UInt8)
  (hb : b.size < 2 ^ 63)
include hL hI

omit hL in
theorem dindAlloc_spec (n : Nat) (s₀ : St) (k : Word) :
    ⦃fun s => s = s₀⦄ invoke p (exec p n) "dind_alloc" [k]
    ⦃fun r s' => LocEq s' s₀ ∧ allocW s₀.mem DLP k = some (r.headD 0, s'.mem); ⊤⦄ := by
  rw [invoke_eq _ hI.dind_alloc]
  simp only [callFn, dindAlloc]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, arena_grind] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, ld64, st64] <;> finish [allocW]

end specs

/-! ## Generated models

One unified model per function: the reads (`decl_cv`'s, `name_get`'s, `expr_get`'s) by their
unified models, the allocations, the capabilities and the push by their word models. -/

/-- **The model of `ind_cv(q, nm, lps, ty)`**: `decl_cv`'s words, then the value's fields
(`cvM`). -/
l_model cv_specE (p : Prog) (hL : IndApplyLookups p) (hI : IndInstallLookups p)
  fns [hI.ind_cv ↦ cvE]
  specs [L.Front.declCv_specE p hL.decl n]
  grind [arena_grind]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **The model of `parse_rule_d(q, rp)`** (`ruleM`). -/
l_model rule_specE (p : Prog) (hL : IndApplyLookups p) (hI : IndInstallLookups p)
  fns [hI.parse_rule_d ↦ ruleE]
  specs [nameGet_specE p hL.decl.expr.front n, exprGet_specE p hL.decl.expr n]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **The model of `ind_caps(q, f)`** (`capsM`). -/
l_model caps_spec (p : Prog) (hI : IndInstallLookups p)
  fns [hI.ind_caps ↦ capsW void]
  grind [arena_grind]

/-- `capsW` by its memory `capsM`. -/
theorem capsW_eq (m : Mem) (q f : Word) : capsW m q f = some (capsM m q f) := rfl

/-- **The model of `ind_rules_go(lo, o, l, j)`.** -/
l_model rulesGo_specE (p : Prog) (hL : IndApplyLookups p) (hI : IndInstallLookups p)
  fns [hI.ind_rules_go ↦ rulesGoE]
  specs [rule_specE p hL hI n]
  grind [arena_grind]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **The model of `ind_rules(o, l)`**: the slice `(lo, l)`. -/
l_model rules_specE (p : Prog) (hL : IndApplyLookups p) (hI : IndInstallLookups p)
  fns [hI.ind_rules ↦ rulesE tuple]
  specs [dindAlloc_spec p hI n, rulesGo_specE p hL hI n]
  grind [arena_grind]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **The model of `ind_type(t)`**: the record's pointer. -/
l_model type_specE (p : Prog) (hL : IndApplyLookups p) (hI : IndInstallLookups p)
  fns [hI.ind_type ↦ typeE]
  specs [dindAlloc_spec p hI n, cv_specE p hL hI n, caps_spec p hI n]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **The model of `ind_ctor(c)`**: the record's pointer. -/
l_model ctorR_specE (p : Prog) (hL : IndApplyLookups p) (hI : IndInstallLookups p)
  fns [hI.ind_ctor ↦ ctorRE]
  specs [dindAlloc_spec p hI n, cv_specE p hL hI n]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **The model of `ind_rec(r)`**: the record's pointer. -/
l_model recR_specE (p : Prog) (hL : IndApplyLookups p) (hI : IndInstallLookups p)
  fns [hI.ind_rec ↦ recRE]
  specs [dindAlloc_spec p hI n, rules_specE p hL hI n, cv_specE p hL hI n]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **The model of `inst_types(bo, to, tn, j)`.** -/
l_model instTypes_specE (p : Prog) (hL : IndApplyLookups p) (hI : IndInstallLookups p)
  fns [hI.inst_types ↦ instTypesE]
  specs [type_specE p hL hI n]
  grind [arena_grind]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **The model of `inst_ctors(bo, oo, on, j)`.** -/
l_model instCtors_specE (p : Prog) (hL : IndApplyLookups p) (hI : IndInstallLookups p)
  fns [hI.inst_ctors ↦ instCtorsE]
  specs [ctorR_specE p hL hI n]
  grind [arena_grind] extra [L.Arena.ld64_rdW_specE]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **The model of `inst_recs(bo, ro, rn, j)`.** -/
l_model instRecs_specE (p : Prog) (hL : IndApplyLookups p) (hI : IndInstallLookups p)
  fns [hI.inst_recs ↦ instRecsE]
  specs [recR_specE p hL hI n]
  grind [arena_grind]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

/-- **The model of `install_ind_d(to, tn, oo, on, ro, rn, np)`.** -/
l_model install_specE (p : Prog) (hL : IndApplyLookups p) (hI : IndInstallLookups p)
  fns [hI.install_ind_d ↦ installE]
  specs [dindAlloc_spec p hI n, instTypes_specE p hL hI n, instCtors_specE p hL hI n,
    instRecs_specE p hL hI n, declPush_spec p hL.decl n]
  grind [arena_grind]
  unified nv [closedNV p _root_.L.Checker.nvFns = true, _root_.L.Checker.nv_mem]

end L.Front.Ind
