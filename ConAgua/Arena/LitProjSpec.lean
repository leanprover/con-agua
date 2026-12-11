module

public import ConAgua.Arena.WhnfBase
public import ConAgua.Arena.LitProj

@[expose] public section

/-!
# The specs of `LitProj.lean`'s functions (lane `ronsync17`, helper `ronsync17-core`)

What the core's refinements take of `lit_proj`, `str_table_ok`, `byte_table_ok`,
`byte_lit_stored` and `str_of_list_expand`; proved in `LitProjRefine.lean` and `LitProjOfList.lean`.
-/

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Arena

/-- `str_table_ok(vis)` refines `strTableOk fe`: a read (memory and twin state unchanged). -/
def StrTableOkOK (p : Prog) : Prop :=
  ∀ (n : Nat) (s₀ : St) (a₀ : AState) (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv)
    (M : ModeMaps) (eb : Word), CoreS dn s₀.mem a₀ vis fe M eb →
    ⦃fun s => s = s₀⦄ invoke p (exec p n) "str_table_ok" [vis]
    ⦃fun r s' => LocEq s' s₀ ∧ s'.mem = s₀.mem ∧ (strTableOk fe).run a₀ = .ok (decBool r, a₀) ∧
      (r.headD 0).toNat ≤ 1; ⊤⦄

/-- `byte_table_ok(vis)` refines `byteTableOk fe`: a read. -/
def ByteTableOkOK (p : Prog) : Prop :=
  ∀ (n : Nat) (s₀ : St) (a₀ : AState) (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv)
    (M : ModeMaps) (eb : Word), CoreS dn s₀.mem a₀ vis fe M eb →
    ⦃fun s => s = s₀⦄ invoke p (exec p n) "byte_table_ok" [vis]
    ⦃fun r s' => LocEq s' s₀ ∧ s'.mem = s₀.mem ∧ (byteTableOk fe).run a₀ = .ok (decBool r, a₀) ∧
      (r.headD 0).toNat ≤ 1; ⊤⦄

/-- `byte_lit_stored(vis)` is `fe.byteLitStoredBy`: a read. -/
def ByteLitStoredOK (p : Prog) : Prop :=
  ∀ (n : Nat) (s₀ : St) (vis : Word) (fe : IFEnv), EnvR s₀.mem vis fe →
    ⦃fun s => s = s₀⦄ invoke p (exec p n) "byte_lit_stored" [vis]
    ⦃fun r s' => LocEq s' s₀ ∧ s'.mem = s₀.mem ∧ fe.byteLitStoredBy = decBool r; ⊤⦄

/-- `lit_proj(vis, sn, i, c)` refines `litProj? fe sn i c`: `(0, 0)` none, `(1, x)` the
projection. -/
def LitProjOK (p : Prog) : Prop :=
  ∀ (n : Nat) (s₀ : St) (a₀ : AState) (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv)
    (M : ModeMaps) (eb sn i c : Word), CoreS dn s₀.mem a₀ vis fe M eb → HW sn → HW c →
    CoreSpec p n "lit_proj" [vis, sn, i, c] (litProj? fe (decI sn) i.toNat (decE c)) decOptR s₀ a₀
      dn vis fe M eb ResW

/-- `str_of_list_expand(vis, a, b)` refines `strOfListExpand fe a b` (the old string-literal rule's
expansion in `lazy_delta_step`): `(0, 0)` none, `(1, x)`. -/
def StrOfListExpandOK (p : Prog) : Prop :=
  ∀ (n : Nat) (s₀ : St) (a₀ : AState) (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv)
    (M : ModeMaps) (eb a b : Word), CoreS dn s₀.mem a₀ vis fe M eb → HW a → HW b →
    CoreSpec p n "str_of_list_expand" [vis, a, b] (strOfListExpand fe (decE a) (decE b)) decOptR s₀
      a₀ dn vis fe M eb ResW

end L.Arena
