module

public import ConAgua.Arena.DeclByteGuard
public import ConAgua.Arena.WhnfProjRefine
public import ConAgua.Arena.LevelZero
import ConAgua.Arena.WhnfProjRefine2
import ConAgua.Arena.FormerNZRef
import ConAgua.Arena.ProjGuardRef
import ConAgua.Arena.IndPartsSpec.RecTW
import ConAgua.Arena.DefEqLeaves
import ConAgua.Arena.InferLeaves
import ConAgua.Arena.DefEqMid
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import Std.WP.Triple.SpecLemmas
import all ConAgua.Arena.DeclArmsByte

@[expose] public section

/-!
# The byte array operations' projection towers under `CoreS` (lane `ronsync17`, helper `ronsync17-byte2`)

`app_of_const`, `struct_type_valued`, `field_body_ok`, `byte_field_ok`, `bit_vec_fin_ok`,
`byte_tower_ok`, `char_tower_ok`, `byte_op_tower_ok` (`DeclArmsByte.lean`), each a `CoreRef` of its
twin (con-ron's `Core.lean`, "The certified byte array operations"), at the view the gate pops back
to; their callees `find_proj` (`findProj_refines`), `former_res_sort` (`frsV_ok`) and
`lv_always_zero` (`lvAz_core`) are the core's.
-/

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Arena

open L.Ind

/-- The lookups of the towers' proofs. -/
structure ByteTowerProg (p : Prog) : Prop extends ByteGuardProg p where
  proj : ProjProg p
  lAppOfConst : p.lookup "app_of_const" = some appOfConstL
  lStructTypeValued : p.lookup "struct_type_valued" = some structTypeValuedL
  lFieldBodyOk : p.lookup "field_body_ok" = some fieldBodyOkL
  lByteFieldOk : p.lookup "byte_field_ok" = some byteFieldOkL
  lBitVecFinOk : p.lookup "bit_vec_fin_ok" = some bitVecFinOkL
  lByteTowerOk : p.lookup "byte_tower_ok" = some byteTowerOkL
  lCharTowerOk : p.lookup "char_tower_ok" = some charTowerOkL
  lByteOpTowerOk : p.lookup "byte_op_tower_ok" = some byteOpTowerOkL
  lFormerResSort : p.lookup "former_res_sort" = some formerResSortL
  lPiResult : p.lookup "pi_result" = some piResultL
  lLvAlwaysZero : p.lookup "lv_always_zero" = some lvAlwaysZero
  lLvNode : p.lookup "lv_node" = some lvNode
  lLhPush : p.lookup "lh_push" = some lhPush
  lLvZero : p.lookup "lv_zero" = some lvZero

/-- The `FieldBody` `(kind, n)` stands for: `kind 0` `appOf n`, any other `isConst n`
(`field_body_ok`'s test). -/
def decFB (kind n : Word) : FieldBody :=
  if kind = 0 then .appOf (decI n) else .isConst (decI n)

section calls
variable {p : Prog} (hp : ByteTowerProg p) {n : Nat} {dn : NIdx → Option ConLeche.Name} {m m' : Mem}
  {a : AState} {vis : Word} {fe : IFEnv} {M : ModeMaps} {eb : Word} {r : List Word}
include hp

/-- **`app_of_const` refines `appOfConst`.** -/
@[refines ConRon.Arena.appOfConst]
theorem appOfConst_call (hS : CoreS dn m a vis fe M eb) {nw e : Word} (hn : HW nw) (he : HW e)
    (h : callW p n "app_of_const" [nw, e] m = some (r, m')) :
    CoreRef (appOfConst (decI nw) (decE e)) a decBool dn m vis fe M eb r m' := by
  sorry

/-- **`struct_type_valued` refines `structTypeValued`.** -/
@[refines ConRon.Arena.structTypeValued]
theorem structTypeValued_call (hS : CoreS dn m a vis fe M eb) {t : Word} (ht : HW t)
    (h : callW p n "struct_type_valued" [vis, t] m = some (r, m')) :
    CoreRef (structTypeValued fe (decI t)) a decBool dn m vis fe M eb r m' := by
  sorry

/-- **`field_body_ok` refines `fieldBodyOk`.** -/
@[refines ConRon.Arena.fieldBodyOk]
theorem fieldBodyOk_call (hS : CoreS dn m a vis fe M eb) {kind nw e : Word} (hn : HW nw)
    (he : HW e) (h : callW p n "field_body_ok" [kind, nw, e] m = some (r, m')) :
    CoreRef (fieldBodyOk (decFB kind nw) (decE e)) a decBool dn m vis fe M eb r m' := by
  sorry

/-- **`byte_field_ok` refines `byteFieldOk`.** -/
@[refines ConRon.Arena.byteFieldOk]
theorem byteFieldOk_call (hS : CoreS dn m a vis fe M eb) {t np kind nw : Word} (ht : HW t)
    (hn : HW nw) (h : callW p n "byte_field_ok" [vis, t, np, kind, nw] m = some (r, m')) :
    CoreRef (byteFieldOk fe (decI t) np.toNat (decFB kind nw)) a decBool dn m vis fe M eb r m' := by
  sorry

/-- **`bit_vec_fin_ok` refines `bitVecFinOk`.** -/
@[refines ConRon.Arena.bitVecFinOk]
theorem bitVecFinOk_call (hS : CoreS dn m a vis fe M eb)
    (h : callW p n "bit_vec_fin_ok" [vis] m = some (r, m')) :
    CoreRef (bitVecFinOk fe) a decBool dn m vis fe M eb r m' := by
  sorry

/-- **`byte_tower_ok` refines `byteTowerOk`.** -/
@[refines ConRon.Arena.byteTowerOk]
theorem byteTowerOk_call (hS : CoreS dn m a vis fe M eb)
    (h : callW p n "byte_tower_ok" [vis] m = some (r, m')) :
    CoreRef (byteTowerOk fe) a decBool dn m vis fe M eb r m' := by
  sorry

/-- **`char_tower_ok` refines `charTowerOk`.** -/
@[refines ConRon.Arena.charTowerOk]
theorem charTowerOk_call (hS : CoreS dn m a vis fe M eb)
    (h : callW p n "char_tower_ok" [vis] m = some (r, m')) :
    CoreRef (charTowerOk fe) a decBool dn m vis fe M eb r m' := by
  sorry

/-- **`byte_op_tower_ok` refines `byteOpTowerOk`.** -/
@[refines ConRon.Arena.byteOpTowerOk]
theorem byteOpTowerOk_call (hS : CoreS dn m a vis fe M eb) {c : Word} (hc : HW c)
    (h : callW p n "byte_op_tower_ok" [vis, c] m = some (r, m')) :
    CoreRef (byteOpTowerOk fe (decI c)) a decBool dn m vis fe M eb r m' := by
  sorry

end calls

end L.Arena
