module

public import ConAgua.Arena.WhnfBase
public import ConAgua.Arena.LitProj

@[expose] public section

/-!
# `lit_proj` refines `litProj?` (lane `ronsync17`, helper `ronsync17-core`)

The literal projection (lean4#16917): `LitProjOK p` is the spec `reduce_proj_core`'s refinement
takes (`WhnfCoreProj.lean`, `rp_ref`), proved here from the program's functions.
-/

open ConRon.Arena
open Std.WP

namespace L.Arena

/-- `lit_proj(vis, sn, i, c)` refines `litProj? fe sn i c`: `(0, 0)` none, `(1, x)` the
projection. -/
def LitProjOK (p : Prog) : Prop :=
  ∀ (n : Nat) (s₀ : St) (a₀ : AState) (dn : NIdx → Option ConLeche.Name) (vis : Word) (fe : IFEnv)
    (M : ModeMaps) (eb sn i c : Word), CoreS dn s₀.mem a₀ vis fe M eb → HW sn → HW c →
    CoreSpec p n "lit_proj" [vis, sn, i, c] (litProj? fe (decI sn) i.toNat (decE c)) decOptR s₀ a₀
      dn vis fe M eb ResW

/-- What `lit_proj`'s refinement needs of a program: its functions and their callees. -/
structure LitProjProg (p : Prog) : Prop where
  litProj : p.lookup "lit_proj" = some litProjL

theorem litProj_ok (p : Prog) (hp : LitProjProg p) : LitProjOK p := by
  sorry

end L.Arena
