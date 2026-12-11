module

public import ConAgua.Arena.NeedsRef2
import ConAgua.Arena.StubNamesRefine
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import ConAgua.L.ModelGen
import ConAgua.Arena.Verdict
public import Std.WP.Tactic
import all ConAgua.Arena.Needs
import all ConAgua.Arena.DeclArmsByte

@[expose] public section

/-!
# What a record reads, in L: the literal summands of a pinned constant's footprint (lane `ronsync17`)

`str_footprint`, `of_list_footprint`, `byte_op_reads`, `pin_footprint_lits` against the twin's
`strFootprint`, `ofListFootprint`, `byteOpReads`, `pinFootprintLits`. The twin returns lists that
`pinFootprintLits` appends (`nidxAppend`); L pushes each name as it reads it (`pin_at`, then
`needs_name`: `pinName`), so a refinement says the stack grew by the twin's list.
-/

open ConRon.Arena
open Std.WP
open scoped Lean.Order

set_option experimental.vcgen true

namespace L.Arena

open L.Ind L.Stubs

/-- One `pin_at(k)`, then `needs_name` of its result, in a model's continuation chain. -/
macro "pnstep " hW:ident ", " k1:ident ", " k2:ident " => " c:ident ", " d:ident : tactic =>
  `(tactic| (replace $hW:ident := opt_some $hW:ident rfl
             obtain ⟨⟨_, _⟩, $c:ident, $hW:ident⟩ := $hW:ident
             rw [$k1:ident] at $hW:ident
             replace $hW:ident := opt_some $hW:ident rfl
             obtain ⟨⟨_, _⟩, $d:ident, $hW:ident⟩ := $hW:ident
             rw [$k2:ident] at $hW:ident))

/-- The model of `byte_op_reads`. -/
l_model byteOpReads_specW (p : Prog) (hf : p.lookup "byte_op_reads" = some byteOpReadsL)
  fns [hf ↦ byteOpReadsW list]
  specs [callW_spec p n "pin_at", callW_spec p n "needs_name"]
  grind [arena_grind] fold [tierW, idxW, erRd]
  extra [ld64_rdW_specE, evalE_tld, tld, evalE_cnt, tcntM, evalE_tierE, evalE_idxE, evalE_idxAE, evalE_idxGE, evalE_tagE]

/-- The lookups of the literal summands. -/
structure NeedsLitProg (p : Prog) : Prop where
  sf : p.lookup "str_footprint" = some strFootprintL
  olf : p.lookup "of_list_footprint" = some ofListFootprintL
  bor : p.lookup "byte_op_reads" = some byteOpReadsL
  pfl : p.lookup "pin_footprint_lits" = some pinFootprintLitsL

section steps
variable {p : Prog} (P : NeedsProg p) {vis : Word} {fe : IFEnv} {a : AState}
include P

/-- **A `pin_at(k)`, then `needs_name` of its result**: the twin's `pinAt k`, the name pushed,
the walk's frame, the stage kept. -/
theorem pinName {n : Nat} {m m₁ m₂ : Mem} {k : Word} {r₁ r₂ : List Word} {x : NeedsSt}
    (hc₁ : callW p n "pin_at" [k] m = some (r₁, m₁))
    (hc₂ : callW p n "needs_name" [r₁.headD 0] m₁ = some (r₂, m₂)) (hS : StageR vis fe m a)
    (hx : NdR m x) :
    (pinAt k.toNat).run a = .ok (decI (r₁.headD 0), a) ∧ NdR m₂ (x.name (decI (r₁.headD 0))) ∧
      MemFrame ndA ndC m m₂ ∧ StageR vis fe m₂ a := by
  obtain ⟨rfl, hw, hrun⟩ := pinCall P hc₁ hS
  obtain ⟨hx', hf⟩ := needsName_step P hc₂ hx hw
  exact ⟨hrun, hx', hf, (hS.ndFrame hf).1⟩

/-- **`str_footprint()` refines `strFootprint`**: the byte array literal's twelve names,
`String.ofByteArray`, `ByteArray.IsValidUTF8`, pushed. -/
@[refines ConRon.Arena.strFootprint]
theorem strFootprint_ref {n : Nat} {m m' : Mem} {r : List Word} {x : NeedsSt}
    (hc : callW p n "str_footprint" [] m = some (r, m')) (hS : StageR vis fe m a) (hx : NdR m x)
    (hF : PinsFull m a.pins) (L : NeedsLitProg p) (xs : List NIdx) :
    ∃ ys, (strFootprint xs).run a = .ok (xs ++ ys, a) ∧ NdR m' ⟨x.seen, x.acc ++ ys⟩ ∧
      MemFrame ndA ndC m m' ∧ StageR vis fe m' a := by
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (strFootprint_specW p L.sf n _) hc
  rcases n with _ | n
  · rw [strFootprintW.eq_1] at hW; cases hW
  rw [strFootprintW.arm1] at hW
  pnstep hW, strFootprintW.k_pin_at.arm1, strFootprintW.k_needs_name.arm1 => c1, d1
  obtain ⟨e1, hx1, f1, hS1⟩ := pinName P c1 d1 hS hx
  pnstep hW, strFootprintW.k_pin_at_2.arm1, strFootprintW.k_needs_name_2.arm1 => c2, d2
  obtain ⟨e2, hx2, f2, hS2⟩ := pinName P c2 d2 hS1 hx1
  pnstep hW, strFootprintW.k_pin_at_3.arm1, strFootprintW.k_needs_name_3.arm1 => c3, d3
  obtain ⟨e3, hx3, f3, hS3⟩ := pinName P c3 d3 hS2 hx2
  pnstep hW, strFootprintW.k_pin_at_4.arm1, strFootprintW.k_needs_name_4.arm1 => c4, d4
  obtain ⟨e4, hx4, f4, hS4⟩ := pinName P c4 d4 hS3 hx3
  pnstep hW, strFootprintW.k_pin_at_5.arm1, strFootprintW.k_needs_name_5.arm1 => c5, d5
  obtain ⟨e5, hx5, f5, hS5⟩ := pinName P c5 d5 hS4 hx4
  pnstep hW, strFootprintW.k_pin_at_6.arm1, strFootprintW.k_needs_name_6.arm1 => c6, d6
  obtain ⟨e6, hx6, f6, hS6⟩ := pinName P c6 d6 hS5 hx5
  pnstep hW, strFootprintW.k_pin_at_7.arm1, strFootprintW.k_needs_name_7.arm1 => c7, d7
  obtain ⟨e7, hx7, f7, hS7⟩ := pinName P c7 d7 hS6 hx6
  pnstep hW, strFootprintW.k_pin_at_8.arm1, strFootprintW.k_needs_name_8.arm1 => c8, d8
  obtain ⟨e8, hx8, f8, hS8⟩ := pinName P c8 d8 hS7 hx7
  pnstep hW, strFootprintW.k_pin_at_9.arm1, strFootprintW.k_needs_name_9.arm1 => c9, d9
  obtain ⟨e9, hx9, f9, hS9⟩ := pinName P c9 d9 hS8 hx8
  pnstep hW, strFootprintW.k_pin_at_10.arm1, strFootprintW.k_needs_name_10.arm1 => c10, d10
  obtain ⟨e10, hx10, f10, hS10⟩ := pinName P c10 d10 hS9 hx9
  pnstep hW, strFootprintW.k_pin_at_11.arm1, strFootprintW.k_needs_name_11.arm1 => c11, d11
  obtain ⟨e11, hx11, f11, hS11⟩ := pinName P c11 d11 hS10 hx10
  pnstep hW, strFootprintW.k_pin_at_12.arm1, strFootprintW.k_needs_name_12.arm1 => c12, d12
  obtain ⟨e12, hx12, f12, hS12⟩ := pinName P c12 d12 hS11 hx11
  pnstep hW, strFootprintW.k_pin_at_13.arm1, strFootprintW.k_needs_name_13.arm1 => c13, d13
  obtain ⟨e13, hx13, f13, hS13⟩ := pinName P c13 d13 hS12 hx12
  pnstep hW, strFootprintW.k_pin_at_14.arm1, strFootprintW.k_needs_name_14.arm1 => c14, d14
  obtain ⟨e14, hx14, f14, hS14⟩ := pinName P c14 d14 hS13 hx13
  obtain ⟨-, e⟩ := Prod.mk.inj (Option.some.inj hW)
  rw [← e]
  replace e1 : (pinAt PIN_NAT).run a = _ := e1
  replace e2 : (pinAt PIN_NAT_ZERO).run a = _ := e2
  replace e3 : (pinAt PIN_NAT_SUCC).run a = _ := e3
  replace e4 : (pinAt PIN_BYTE_ARRAY).run a = _ := e4
  replace e5 : (pinAt PIN_BYTE_ARRAY_MK).run a = _ := e5
  replace e6 : (pinAt PIN_ARRAY).run a = _ := e6
  replace e7 : (pinAt PIN_ARRAY_MK).run a = _ := e7
  replace e8 : (pinAt PIN_UINT8).run a = _ := e8
  replace e9 : (pinAt PIN_UINT8_OF_NAT).run a = _ := e9
  replace e10 : (pinAt PIN_LIST).run a = _ := e10
  replace e11 : (pinAt PIN_LIST_NIL).run a = _ := e11
  replace e12 : (pinAt PIN_LIST_CONS).run a = _ := e12
  replace e13 : (pinAt PIN_STRING_OF_BYTE_ARRAY).run a = _ := e13
  replace e14 : (pinAt PIN_BYTE_ARRAY_IS_VALID_UTF8).run a = _ := e14
  refine ⟨_, ?_, by simpa [NeedsSt.name] using hx14, f1.trans (f2.trans (f3.trans (f4.trans (f5.trans (f6.trans (f7.trans (f8.trans (f9.trans (f10.trans (f11.trans (f12.trans (f13.trans f14)))))))))))), hS14⟩
  simp only [strFootprint, strLitNames, natLitNames, pinNat, pinNatZero, pinNatSucc, pinByteArray,
    pinByteArrayMk, pinArray, pinArrayMk, pinUInt8, pinUInt8OfNat, pinList, pinListNil, pinListCons,
    pinString, pinStringOfByteArray, pinByteArrayIsValidUtf8, StateT.run_bind, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14,
    pinAt_run hF PIN_STRING (by decide), except_ok_bind, StateT.run_pure, pure_bind]
  simp [nidxAppend, BYTE_LIT_COUNT]; rfl

end steps

end L.Arena
