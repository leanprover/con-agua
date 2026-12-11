module

public import ConAgua.Arena.LitProjSpec
public import ConAgua.Arena.EnvFlags
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import all ConAgua.Arena.LitProj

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
  flags : EnvFlagsProg p
  litProj : p.lookup "lit_proj" = some litProjL
  byteLitStored : p.lookup "byte_lit_stored" = some byteLitStoredL

/-! ## `byte_lit_stored` -/

/-- **`byte_lit_stored` is its model** (generated). -/
l_model byteLitStored_specW (p : Prog) (hp : p.lookup "byte_lit_stored" = some byteLitStoredL)
  fns [hp ↦ byteLitStoredW]
  specs [callW_spec p n "lits_stored"]
  grind [arena_grind]

theorem strTableOk_ok (p : Prog) (hp : LitProjProg p) : StrTableOkOK p := by
  sorry

theorem byteTableOk_ok (p : Prog) (hp : LitProjProg p) : ByteTableOkOK p := by
  sorry

/-- **`byte_lit_stored(vis)` is `fe.byteLitStoredBy`**: `natLitStoredBy`, then the nine names of
the byte array literal (`litsStored 3 12`). -/
@[refines ConRon.Arena.IFEnv.byteLitStoredBy]
theorem byteLitStored_ok (p : Prog) (hp : LitProjProg p) : ByteLitStoredOK p := by
  intro n s₀ vis fe hE
  refine triple_post (byteLitStored_specW p hp.byteLitStored n s₀ vis) fun r s ⟨hL, hm⟩ => ?_
  cases n with
  | zero => rw [byteLitStoredW.eq_1] at hm; cases hm
  | succ n =>
  rw [byteLitStoredW.arm1] at hm
  rcases c1 : callW p n "lits_stored" [vis, 0, 3] s₀.mem with _ | ⟨r₁, m₁⟩
  · rw [c1, byteLitStoredW.k_lits_stored.none] at hm; cases hm
  rw [c1] at hm
  obtain ⟨s₁, hs₁, -, hm₁, h₁⟩ := triple_of_callW (s₀ := ⟨s₀.mem, Locals.init []⟩)
    (litsStored_refines hp.flags n ⟨s₀.mem, Locals.init []⟩ vis 0 3 hE (by decide)) c1
  have e₁ : m₁ = s₀.mem := hs₁.symm.trans hm₁
  subst e₁
  by_cases z : r₁.headD 0 = 0
  · rw [byteLitStoredW.k_lits_stored.arm1 _ _ _ _ _ z] at hm
    simp only [Option.some.injEq, Prod.mk.injEq] at hm
    obtain ⟨hr, hm⟩ := hm
    refine ⟨hL, hm.symm, ?_⟩
    have hn : fe.natLitStoredBy = false := by
      show fe.litsStored (UInt64.toNat 0) (UInt64.toNat 3) = false; rw [← h₁, z]; rfl
    simp only [IFEnv.byteLitStoredBy, hn, Bool.false_and, decBool, ← hr]; rfl
  rw [byteLitStoredW.k_lits_stored.arm2 _ _ _ _ _ z] at hm
  rcases c2 : callW p n "lits_stored" [vis, 3, 12] s₀.mem with _ | ⟨r₂, m₂⟩
  · rw [c2, byteLitStoredW.k_lits_stored_2.none] at hm; cases hm
  rw [c2, byteLitStoredW.k_lits_stored_2.arm1] at hm
  simp only [Option.some.injEq, Prod.mk.injEq] at hm
  obtain ⟨hr, hm⟩ := hm
  obtain ⟨s₂, hs₂, -, hm₂, h₂⟩ := triple_of_callW (s₀ := ⟨s₀.mem, Locals.init []⟩)
    (litsStored_refines hp.flags n ⟨s₀.mem, Locals.init []⟩ vis 3 12 hE (by decide)) c2
  refine ⟨hL, hm.symm.trans (hs₂.symm.trans hm₂), ?_⟩
  have hn : fe.natLitStoredBy = true := by
    show fe.litsStored (UInt64.toNat 0) (UInt64.toNat 3) = true; rw [← h₁]; simpa using z
  show (fe.natLitStoredBy && fe.litsStored (UInt64.toNat 3) (UInt64.toNat 12)) = _
  rw [hn, Bool.true_and, ← h₂, decBool, hr]

theorem litProj_ok (p : Prog) (hp : LitProjProg p) : LitProjOK p := by
  sorry

theorem strOfListExpand_ok (p : Prog) (hp : LitProjProg p) : StrOfListExpandOK p := by
  sorry

end L.Arena
