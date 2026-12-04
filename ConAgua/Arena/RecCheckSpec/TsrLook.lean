module

public import ConAgua.Arena.RecCheckSpec.ArfW
public import ConAgua.Arena.RecCheckSpec.RcLook

@[expose] public section

/-!
# TsrLook

`TsrLook`.
-/

noncomputable section

set_option experimental.vcgen true

open ConRon.Arena
open Std.WP
open scoped Lean.Order

namespace L.Ind

open L.Arena

local notation "V" => ConLeche.CheckMode.verified

/-- The lookups of the rule records' copies (`er_from_iw`) and the class reads. -/
structure TsrLook (p : Prog) : Prop where
  rc : RcLook p
  arf : ArfLook p
  ea : p.lookup "erec_alloc" = some erecAlloc
  efg : p.lookup "er_from_iw_go" = some erFromIwGo
  ef : p.lookup "er_from_iw" = some erFromIw
  ic : p.lookup "iw_copy" = some iwCopy
  sc : p.lookup "sl_cons" = some slCons

end L.Ind

end
