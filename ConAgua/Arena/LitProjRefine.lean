module

public import ConAgua.Arena.LitProjSpec

@[expose] public section

/-!
# `lit_proj` refines `litProj?` (lane `ronsync17`, helper `ronsync17-core`)

The literal projection (lean4#16917) and the old string-literal rule's expansion: the specs of
`LitProjSpec.lean`, proved here from the program's functions.
-/

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Arena

/-- What `lit_proj`'s refinement needs of a program: its functions and their callees. -/
structure LitProjProg (p : Prog) : Prop where
  litProj : p.lookup "lit_proj" = some litProjL

theorem strTableOk_ok (p : Prog) (hp : LitProjProg p) : StrTableOkOK p := by
  sorry

theorem byteTableOk_ok (p : Prog) (hp : LitProjProg p) : ByteTableOkOK p := by
  sorry

theorem byteLitStored_ok (p : Prog) (hp : LitProjProg p) : ByteLitStoredOK p := by
  sorry

theorem litProj_ok (p : Prog) (hp : LitProjProg p) : LitProjOK p := by
  sorry

theorem strOfListExpand_ok (p : Prog) (hp : LitProjProg p) : StrOfListExpandOK p := by
  sorry

end L.Arena
