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

/-- One call in a model's continuation chain: its run, then the continuation's arm `K`. -/
macro "pstep " hW:ident ", " K:term " => " r:ident ", " c:ident : tactic =>
  `(tactic| (replace $hW:ident := opt_some $hW:ident rfl
             obtain ⟨⟨$r:ident, _⟩, $c:ident, $hW:ident⟩ := $hW:ident
             rw [$K:term] at $hW:ident))

/-- A filled pin table across a frame that keeps `PINS`. -/
theorem PinsFull.frame {A : List TieredArray} {C : List Word} {m m' : Mem} {ps : Pins}
    (hf : MemFrame A C m m') (hA : (PINS : TieredArray) ∉ A) (h : PinsFull m ps) : PinsFull m' ps :=
  PinsFull.congr (hf.arr _ hA (by decide)) h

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

/-- The twin's `pinFootprintLits` from `String`'s summand on. -/
def pflTail1 (n : NIdx) (xs : List NIdx) : AM (List NIdx) := do
  let sn ← pinString
  let xs ← if n == sn then strFootprint xs else pure xs
  let gs ← ofListGateNames
  if gs.contains n then ofListFootprint n xs else pure xs

/-- The twin's `pinFootprintLits` from the old rule's summand on. -/
def pflTail2 (n : NIdx) (xs : List NIdx) : AM (List NIdx) := do
  let gs ← ofListGateNames
  if gs.contains n then ofListFootprint n xs else pure xs

theorem pflTail1_eq (n : NIdx) (xs : List NIdx) : pflTail1 n xs = (do
    let sn ← pinString
    let xs ← if n == sn then strFootprint xs else pure xs
    pflTail2 n xs) := rfl

theorem pinFootprintLits_eq (n : NIdx) (xs : List NIdx) : pinFootprintLits n xs = (do
    let bs ← byteOpNames
    let xs ← if bs.contains n then do
        let rs ← byteOpReads n
        pure (nidxAppend xs rs 0 rs.length)
      else pure xs
    pflTail1 n xs) := rfl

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
    (hF : PinsFull m a.pins) (L : NeedsLitProg p) :
    ∃ ys, (∀ xs, (strFootprint xs).run a = .ok (xs ++ ys, a)) ∧ NdR m' ⟨x.seen, x.acc ++ ys⟩ ∧
      MemFrame ndA ndC m m' ∧ StageR vis fe m' a := by
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (strFootprint_specW p L.sf n _) hc
  rcases n with _ | n
  · rw [strFootprintW.eq_1] at hW; cases hW
  rw [strFootprintW.arm1] at hW
  pstep hW, strFootprintW.k_pin_at.arm1 => r1, c1
  pstep hW, strFootprintW.k_needs_name.arm1 => q1, d1
  obtain ⟨e1, hx1, f1, hS1⟩ := pinName P c1 d1 hS hx
  replace e1 : (pinAt PIN_NAT).run a = _ := e1
  pstep hW, strFootprintW.k_pin_at_2.arm1 => r2, c2
  pstep hW, strFootprintW.k_needs_name_2.arm1 => q2, d2
  obtain ⟨e2, hx2, f2, hS2⟩ := pinName P c2 d2 hS1 hx1
  replace e2 : (pinAt PIN_NAT_ZERO).run a = _ := e2
  pstep hW, strFootprintW.k_pin_at_3.arm1 => r3, c3
  pstep hW, strFootprintW.k_needs_name_3.arm1 => q3, d3
  obtain ⟨e3, hx3, f3, hS3⟩ := pinName P c3 d3 hS2 hx2
  replace e3 : (pinAt PIN_NAT_SUCC).run a = _ := e3
  pstep hW, strFootprintW.k_pin_at_4.arm1 => r4, c4
  pstep hW, strFootprintW.k_needs_name_4.arm1 => q4, d4
  obtain ⟨e4, hx4, f4, hS4⟩ := pinName P c4 d4 hS3 hx3
  replace e4 : (pinAt PIN_BYTE_ARRAY).run a = _ := e4
  pstep hW, strFootprintW.k_pin_at_5.arm1 => r5, c5
  pstep hW, strFootprintW.k_needs_name_5.arm1 => q5, d5
  obtain ⟨e5, hx5, f5, hS5⟩ := pinName P c5 d5 hS4 hx4
  replace e5 : (pinAt PIN_BYTE_ARRAY_MK).run a = _ := e5
  pstep hW, strFootprintW.k_pin_at_6.arm1 => r6, c6
  pstep hW, strFootprintW.k_needs_name_6.arm1 => q6, d6
  obtain ⟨e6, hx6, f6, hS6⟩ := pinName P c6 d6 hS5 hx5
  replace e6 : (pinAt PIN_ARRAY).run a = _ := e6
  pstep hW, strFootprintW.k_pin_at_7.arm1 => r7, c7
  pstep hW, strFootprintW.k_needs_name_7.arm1 => q7, d7
  obtain ⟨e7, hx7, f7, hS7⟩ := pinName P c7 d7 hS6 hx6
  replace e7 : (pinAt PIN_ARRAY_MK).run a = _ := e7
  pstep hW, strFootprintW.k_pin_at_8.arm1 => r8, c8
  pstep hW, strFootprintW.k_needs_name_8.arm1 => q8, d8
  obtain ⟨e8, hx8, f8, hS8⟩ := pinName P c8 d8 hS7 hx7
  replace e8 : (pinAt PIN_UINT8).run a = _ := e8
  pstep hW, strFootprintW.k_pin_at_9.arm1 => r9, c9
  pstep hW, strFootprintW.k_needs_name_9.arm1 => q9, d9
  obtain ⟨e9, hx9, f9, hS9⟩ := pinName P c9 d9 hS8 hx8
  replace e9 : (pinAt PIN_UINT8_OF_NAT).run a = _ := e9
  pstep hW, strFootprintW.k_pin_at_10.arm1 => r10, c10
  pstep hW, strFootprintW.k_needs_name_10.arm1 => q10, d10
  obtain ⟨e10, hx10, f10, hS10⟩ := pinName P c10 d10 hS9 hx9
  replace e10 : (pinAt PIN_LIST).run a = _ := e10
  pstep hW, strFootprintW.k_pin_at_11.arm1 => r11, c11
  pstep hW, strFootprintW.k_needs_name_11.arm1 => q11, d11
  obtain ⟨e11, hx11, f11, hS11⟩ := pinName P c11 d11 hS10 hx10
  replace e11 : (pinAt PIN_LIST_NIL).run a = _ := e11
  pstep hW, strFootprintW.k_pin_at_12.arm1 => r12, c12
  pstep hW, strFootprintW.k_needs_name_12.arm1 => q12, d12
  obtain ⟨e12, hx12, f12, hS12⟩ := pinName P c12 d12 hS11 hx11
  replace e12 : (pinAt PIN_LIST_CONS).run a = _ := e12
  pstep hW, strFootprintW.k_pin_at_13.arm1 => r13, c13
  pstep hW, strFootprintW.k_needs_name_13.arm1 => q13, d13
  obtain ⟨e13, hx13, f13, hS13⟩ := pinName P c13 d13 hS12 hx12
  replace e13 : (pinAt PIN_STRING_OF_BYTE_ARRAY).run a = _ := e13
  pstep hW, strFootprintW.k_pin_at_14.arm1 => r14, c14
  pstep hW, strFootprintW.k_needs_name_14.arm1 => q14, d14
  obtain ⟨e14, hx14, f14, hS14⟩ := pinName P c14 d14 hS13 hx13
  replace e14 : (pinAt PIN_BYTE_ARRAY_IS_VALID_UTF8).run a = _ := e14
  obtain ⟨-, e⟩ := Prod.mk.inj (Option.some.inj hW)
  rw [← e]
  refine ⟨[decI (r1.headD 0), decI (r2.headD 0), decI (r3.headD 0), decI (r4.headD 0), decI (r5.headD 0), decI (r6.headD 0), decI (r7.headD 0), decI (r8.headD 0), decI (r9.headD 0), decI (r10.headD 0), decI (r11.headD 0), decI (r12.headD 0), decI (r13.headD 0), decI (r14.headD 0)], fun xs => ?_, by simpa [NeedsSt.name] using hx14,
    f1.trans (f2.trans (f3.trans (f4.trans (f5.trans (f6.trans (f7.trans (f8.trans (f9.trans (f10.trans (f11.trans (f12.trans (f13.trans f14)))))))))))), hS14⟩
  simp only [strFootprint, strLitNames, natLitNames, pinNat, pinNatZero, pinNatSucc, pinByteArray, pinByteArrayMk, pinArray, pinArrayMk, pinUInt8,
    pinUInt8OfNat, pinList, pinListNil, pinListCons, pinString, pinStringOfByteArray,
    pinByteArrayIsValidUtf8, pinChar, pinUInt32, pinBitVec, pinFin, natBleName, pinNatBle, pinEq,
    boolName, pinBool, boolTrueName, pinBoolTrue, pinStringOfList, natAddName, pinNatAdd, natDivName,
    pinNatDiv, natModName, pinNatMod, pinListUtf8Encode, pinByteArraySize, pinByteArrayGetAsNat, StateT.run_bind, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14,
    pinAt_run hF PIN_STRING (by decide), except_ok_bind, StateT.run_pure, pure_bind]
  simp [nidxAppend, BYTE_LIT_COUNT]; rfl

/-- **`of_list_footprint(c)` refines `ofListFootprint`**: `Char`'s, the `Nat` basis', `Bool`'s names, at
`String.ofList` also `String`'s footprint and the UTF-8 names, pushed. -/
@[refines ConRon.Arena.ofListFootprint]
theorem ofListFootprint_ref {n : Nat} {m m' : Mem} {c : Word} {r : List Word} {x : NeedsSt}
    (hc : callW p n "of_list_footprint" [c] m = some (r, m')) (hS : StageR vis fe m a) (hx : NdR m x)
    (hF : PinsFull m a.pins) (L : NeedsLitProg p) (hcw : HW c) :
    ∃ ys, (∀ xs, (ofListFootprint (decI c) xs).run a = .ok (xs ++ ys, a)) ∧
      NdR m' ⟨x.seen, x.acc ++ ys⟩ ∧ MemFrame ndA ndC m m' ∧ StageR vis fe m' a := by
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (ofListFootprint_specW p L.olf n _ c) hc
  rcases n with _ | n
  · rw [ofListFootprintW.eq_1] at hW; cases hW
  rw [ofListFootprintW.arm1] at hW
  pstep hW, ofListFootprintW.k_pin_at.arm1 => r1, c1
  pstep hW, ofListFootprintW.k_needs_name.arm1 => q1, d1
  obtain ⟨e1, hx1, f1, hS1⟩ := pinName P c1 d1 hS hx
  replace e1 : (pinAt PIN_CHAR).run a = _ := e1
  pstep hW, ofListFootprintW.k_pin_at_2.arm1 => r2, c2
  pstep hW, ofListFootprintW.k_needs_name_2.arm1 => q2, d2
  obtain ⟨e2, hx2, f2, hS2⟩ := pinName P c2 d2 hS1 hx1
  replace e2 : (pinAt PIN_UINT32).run a = _ := e2
  pstep hW, ofListFootprintW.k_pin_at_3.arm1 => r3, c3
  pstep hW, ofListFootprintW.k_needs_name_3.arm1 => q3, d3
  obtain ⟨e3, hx3, f3, hS3⟩ := pinName P c3 d3 hS2 hx2
  replace e3 : (pinAt PIN_BIT_VEC).run a = _ := e3
  pstep hW, ofListFootprintW.k_pin_at_4.arm1 => r4, c4
  pstep hW, ofListFootprintW.k_needs_name_4.arm1 => q4, d4
  obtain ⟨e4, hx4, f4, hS4⟩ := pinName P c4 d4 hS3 hx3
  replace e4 : (pinAt PIN_FIN).run a = _ := e4
  pstep hW, ofListFootprintW.k_pin_at_5.arm1 => r5, c5
  pstep hW, ofListFootprintW.k_needs_name_5.arm1 => q5, d5
  obtain ⟨e5, hx5, f5, hS5⟩ := pinName P c5 d5 hS4 hx4
  replace e5 : (pinAt PIN_NAT).run a = _ := e5
  pstep hW, ofListFootprintW.k_pin_at_6.arm1 => r6, c6
  pstep hW, ofListFootprintW.k_needs_name_6.arm1 => q6, d6
  obtain ⟨e6, hx6, f6, hS6⟩ := pinName P c6 d6 hS5 hx5
  replace e6 : (pinAt PIN_NAT_ZERO).run a = _ := e6
  pstep hW, ofListFootprintW.k_pin_at_7.arm1 => r7, c7
  pstep hW, ofListFootprintW.k_needs_name_7.arm1 => q7, d7
  obtain ⟨e7, hx7, f7, hS7⟩ := pinName P c7 d7 hS6 hx6
  replace e7 : (pinAt PIN_NAT_SUCC).run a = _ := e7
  pstep hW, ofListFootprintW.k_pin_at_8.arm1 => r8, c8
  pstep hW, ofListFootprintW.k_needs_name_8.arm1 => q8, d8
  obtain ⟨e8, hx8, f8, hS8⟩ := pinName P c8 d8 hS7 hx7
  replace e8 : (pinAt PIN_NAT_BLE).run a = _ := e8
  pstep hW, ofListFootprintW.k_pin_at_9.arm1 => r9, c9
  pstep hW, ofListFootprintW.k_needs_name_9.arm1 => q9, d9
  obtain ⟨e9, hx9, f9, hS9⟩ := pinName P c9 d9 hS8 hx8
  replace e9 : (pinAt PIN_EQ).run a = _ := e9
  pstep hW, ofListFootprintW.k_pin_at_10.arm1 => r10, c10
  pstep hW, ofListFootprintW.k_needs_name_10.arm1 => q10, d10
  obtain ⟨e10, hx10, f10, hS10⟩ := pinName P c10 d10 hS9 hx9
  replace e10 : (pinAt PIN_BOOL).run a = _ := e10
  pstep hW, ofListFootprintW.k_pin_at_11.arm1 => r11, c11
  pstep hW, ofListFootprintW.k_needs_name_11.arm1 => q11, d11
  obtain ⟨e11, hx11, f11, hS11⟩ := pinName P c11 d11 hS10 hx10
  replace e11 : (pinAt PIN_BOOL_TRUE).run a = _ := e11
  have f11' : MemFrame ndA ndC m _ := f1.trans (f2.trans (f3.trans (f4.trans (f5.trans (f6.trans (f7.trans (f8.trans (f9.trans (f10.trans f11)))))))))
  replace hW := opt_some hW rfl
  obtain ⟨⟨r12, _⟩, c12, hW⟩ := hW
  obtain ⟨rfl, w12, e12⟩ := pinCall P c12 hS11
  replace e12 : (pinAt PIN_STRING_OF_LIST).run a = _ := e12
  have hb : ((decI c : NIdx) == decI (r12.headD 0)) = decide (c = r12.headD 0) := decI_beq _ _ hcw w12
  by_cases hcn : c = r12.headD 0
  · rw [ofListFootprintW.k_pin_at_12.arm2 _ _ _ _ _ hcn] at hW
    pstep hW, ofListFootprintW.k_pin_at_13.arm1 => r13, c13
    pstep hW, ofListFootprintW.k_needs_name_12.arm1 => q13, d13
    obtain ⟨e13, hx13, f13, hS13⟩ := pinName P c13 d13 hS11 hx11
    replace e13 : (pinAt PIN_STRING).run a = _ := e13
    pstep hW, ofListFootprintW.k_str_footprint.arm1 => rz, cz
    obtain ⟨zs, ez, hxz, fz, hSz⟩ := strFootprint_ref P cz hS13 hx13
      (hF.frame (f11'.trans f13) (by decide)) L
    have hS13 := hSz
    pstep hW, ofListFootprintW.k_pin_at_14.arm1 => r14, c14
    pstep hW, ofListFootprintW.k_needs_name_13.arm1 => q14, d14
    obtain ⟨e14, hx14, f14, hS14⟩ := pinName P c14 d14 hS13 hxz
    replace e14 : (pinAt PIN_NAT_ADD).run a = _ := e14
    pstep hW, ofListFootprintW.k_pin_at_15.arm1 => r15, c15
    pstep hW, ofListFootprintW.k_needs_name_14.arm1 => q15, d15
    obtain ⟨e15, hx15, f15, hS15⟩ := pinName P c15 d15 hS14 hx14
    replace e15 : (pinAt PIN_NAT_DIV).run a = _ := e15
    pstep hW, ofListFootprintW.k_pin_at_16.arm1 => r16, c16
    pstep hW, ofListFootprintW.k_needs_name_15.arm1 => q16, d16
    obtain ⟨e16, hx16, f16, hS16⟩ := pinName P c16 d16 hS15 hx15
    replace e16 : (pinAt PIN_NAT_MOD).run a = _ := e16
    pstep hW, ofListFootprintW.k_pin_at_17.arm1 => r17, c17
    pstep hW, ofListFootprintW.k_needs_name_16.arm1 => q17, d17
    obtain ⟨e17, hx17, f17, hS17⟩ := pinName P c17 d17 hS16 hx16
    replace e17 : (pinAt PIN_LIST_UTF8_ENCODE).run a = _ := e17
    obtain ⟨-, e⟩ := Prod.mk.inj (Option.some.inj hW)
    rw [← e]
    refine ⟨[decI (r1.headD 0), decI (r2.headD 0), decI (r3.headD 0), decI (r4.headD 0), decI (r5.headD 0), decI (r6.headD 0), decI (r7.headD 0), decI (r8.headD 0), decI (r9.headD 0), decI (r10.headD 0), decI (r11.headD 0), decI (r13.headD 0)] ++ zs ++ [decI (r14.headD 0), decI (r15.headD 0), decI (r16.headD 0), decI (r17.headD 0)], fun xs => ?_,
      by simpa [NeedsSt.name] using hx17, f11'.trans (f13.trans (fz.trans (f14.trans (f15.trans (f16.trans f17))))), hS17⟩
    simp only [ofListFootprint, litGuardNames, pinNat, pinNatZero, pinNatSucc, pinByteArray, pinByteArrayMk, pinArray, pinArrayMk, pinUInt8,
    pinUInt8OfNat, pinList, pinListNil, pinListCons, pinString, pinStringOfByteArray,
    pinByteArrayIsValidUtf8, pinChar, pinUInt32, pinBitVec, pinFin, natBleName, pinNatBle, pinEq,
    boolName, pinBool, boolTrueName, pinBoolTrue, pinStringOfList, natAddName, pinNatAdd, natDivName,
    pinNatDiv, natModName, pinNatMod, pinListUtf8Encode, pinByteArraySize, pinByteArrayGetAsNat, StateT.run_bind, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17,
      pinAt_run hF PIN_LIST (by decide), pinAt_run hF PIN_LIST_NIL (by decide),
      pinAt_run hF PIN_LIST_CONS (by decide), pinAt_runLit hF PIN_STRING_OF_BYTE_ARRAY (by decide) (by decide),
      pinAt_runLit hF PIN_BYTE_ARRAY (by decide) (by decide), pinAt_runLit hF PIN_BYTE_ARRAY_MK (by decide) (by decide),
      pinAt_runLit hF PIN_ARRAY (by decide) (by decide), pinAt_runLit hF PIN_ARRAY_MK (by decide) (by decide),
      pinAt_runLit hF PIN_UINT8 (by decide) (by decide), pinAt_runLit hF PIN_UINT8_OF_NAT (by decide) (by decide),
      except_ok_bind, StateT.run_pure, pure_bind, hb, hcn, decide_true, ↓reduceIte, ez]
    simp [nidxAppend, NAT_LIT_COUNT, e13, e14, e15, e16, e17, ez, except_ok_bind] <;> rfl
  · rw [ofListFootprintW.k_pin_at_12.arm1 _ _ _ _ _ hcn] at hW
    obtain ⟨-, e⟩ := Prod.mk.inj (Option.some.inj hW)
    rw [← e]
    refine ⟨[decI (r1.headD 0), decI (r2.headD 0), decI (r3.headD 0), decI (r4.headD 0), decI (r5.headD 0), decI (r6.headD 0), decI (r7.headD 0), decI (r8.headD 0), decI (r9.headD 0), decI (r10.headD 0), decI (r11.headD 0)], fun xs => ?_, by simpa [NeedsSt.name] using hx11, f11', hS11⟩
    simp only [ofListFootprint, litGuardNames, pinNat, pinNatZero, pinNatSucc, pinByteArray, pinByteArrayMk, pinArray, pinArrayMk, pinUInt8,
    pinUInt8OfNat, pinList, pinListNil, pinListCons, pinString, pinStringOfByteArray,
    pinByteArrayIsValidUtf8, pinChar, pinUInt32, pinBitVec, pinFin, natBleName, pinNatBle, pinEq,
    boolName, pinBool, boolTrueName, pinBoolTrue, pinStringOfList, natAddName, pinNatAdd, natDivName,
    pinNatDiv, natModName, pinNatMod, pinListUtf8Encode, pinByteArraySize, pinByteArrayGetAsNat, StateT.run_bind, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12,
      pinAt_run hF PIN_STRING (by decide), pinAt_run hF PIN_LIST (by decide), pinAt_run hF PIN_LIST_NIL (by decide),
      pinAt_run hF PIN_LIST_CONS (by decide), pinAt_runLit hF PIN_STRING_OF_BYTE_ARRAY (by decide) (by decide),
      pinAt_runLit hF PIN_BYTE_ARRAY (by decide) (by decide), pinAt_runLit hF PIN_BYTE_ARRAY_MK (by decide) (by decide),
      pinAt_runLit hF PIN_ARRAY (by decide) (by decide), pinAt_runLit hF PIN_ARRAY_MK (by decide) (by decide),
      pinAt_runLit hF PIN_UINT8 (by decide) (by decide), pinAt_runLit hF PIN_UINT8_OF_NAT (by decide) (by decide),
      except_ok_bind, StateT.run_pure, pure_bind, hb, hcn, decide_false, Bool.false_eq_true, ↓reduceIte]
    simp [nidxAppend, NAT_LIT_COUNT] <;> rfl

/-- **`byte_op_reads(c)` refines `byteOpReads`**: the names `byte_op_guard` reads, pushed. -/
@[refines ConRon.Arena.byteOpReads]
theorem byteOpReads_ref {n : Nat} {m m' : Mem} {c : Word} {r : List Word} {x : NeedsSt}
    (hc : callW p n "byte_op_reads" [c] m = some (r, m')) (hS : StageR vis fe m a) (hx : NdR m x)
    (L : NeedsLitProg p) (hcw : HW c) :
    ∃ ys, (byteOpReads (decI c)).run a = .ok (ys, a) ∧ NdR m' ⟨x.seen, x.acc ++ ys⟩ ∧
      MemFrame ndA ndC m m' ∧ StageR vis fe m' a := by
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (byteOpReads_specW p L.bor n _ c) hc
  rcases n with _ | n
  · rw [byteOpReadsW.eq_1] at hW; cases hW
  rw [byteOpReadsW.arm1] at hW
  pstep hW, byteOpReadsW.k_pin_at.arm1 => rs, cs
  obtain ⟨rfl, ws, es⟩ := pinCall P cs hS
  replace es : (pinAt PIN_BYTE_ARRAY_SIZE).run a = _ := es
  pstep hW, byteOpReadsW.k_pin_at_2.arm1 => rg, cg
  obtain ⟨rfl, wg, eg⟩ := pinCall P cg hS
  replace eg : (pinAt PIN_BYTE_ARRAY_GET_AS_NAT).run a = _ := eg
  pstep hW, byteOpReadsW.k_pin_at_3.arm1 => r3, c3
  pstep hW, byteOpReadsW.k_needs_name.arm1 => q3, d3
  obtain ⟨e3, hx3, f3, hS3⟩ := pinName P c3 d3 hS hx
  replace e3 : (pinAt PIN_NAT).run a = _ := e3
  pstep hW, byteOpReadsW.k_pin_at_4.arm1 => r4, c4
  pstep hW, byteOpReadsW.k_needs_name_2.arm1 => q4, d4
  obtain ⟨e4, hx4, f4, hS4⟩ := pinName P c4 d4 hS3 hx3
  replace e4 : (pinAt PIN_NAT_ZERO).run a = _ := e4
  pstep hW, byteOpReadsW.k_pin_at_5.arm1 => r5, c5
  replace hW := opt_some hW rfl
  obtain ⟨⟨q5, _⟩, d5, hW⟩ := hW
  obtain ⟨e5, hx5, f5, hS5⟩ := pinName P c5 d5 hS4 hx4
  replace e5 : (pinAt PIN_NAT_SUCC).run a = _ := e5
  have hb1 : ((decI c : NIdx) == decI (rs.headD 0)) = decide (c = rs.headD 0) := decI_beq _ _ hcw ws
  have hb2 : ((decI c : NIdx) == decI (rg.headD 0)) = decide (c = rg.headD 0) := decI_beq _ _ hcw wg
  by_cases hA : c = rs.headD 0 ∨ c = rg.headD 0
  · rw [byteOpReadsW.k_needs_name_3.arm1 _ _ _ _ _ _ _ hA] at hW
    have hA' : (decide (c = rs.headD 0) || decide (c = rg.headD 0)) = true := by simpa using hA
    pstep hW, byteOpReadsW.k_pin_at_6.arm1 => r6, c6
    pstep hW, byteOpReadsW.k_needs_name_4.arm1 => q6, d6
    obtain ⟨e6, hx6, f6, hS6⟩ := pinName P c6 d6 hS5 hx5
    replace e6 : (pinAt PIN_BYTE_ARRAY).run a = _ := e6
    pstep hW, byteOpReadsW.k_pin_at_7.arm1 => r7, c7
    pstep hW, byteOpReadsW.k_needs_name_5.arm1 => q7, d7
    obtain ⟨e7, hx7, f7, hS7⟩ := pinName P c7 d7 hS6 hx6
    replace e7 : (pinAt PIN_BYTE_ARRAY_MK).run a = _ := e7
    pstep hW, byteOpReadsW.k_pin_at_8.arm1 => r8, c8
    pstep hW, byteOpReadsW.k_needs_name_6.arm1 => q8, d8
    obtain ⟨e8, hx8, f8, hS8⟩ := pinName P c8 d8 hS7 hx7
    replace e8 : (pinAt PIN_ARRAY).run a = _ := e8
    pstep hW, byteOpReadsW.k_pin_at_9.arm1 => r9, c9
    pstep hW, byteOpReadsW.k_needs_name_7.arm1 => q9, d9
    obtain ⟨e9, hx9, f9, hS9⟩ := pinName P c9 d9 hS8 hx8
    replace e9 : (pinAt PIN_ARRAY_MK).run a = _ := e9
    pstep hW, byteOpReadsW.k_pin_at_10.arm1 => r10, c10
    pstep hW, byteOpReadsW.k_needs_name_8.arm1 => q10, d10
    obtain ⟨e10, hx10, f10, hS10⟩ := pinName P c10 d10 hS9 hx9
    replace e10 : (pinAt PIN_UINT8).run a = _ := e10
    pstep hW, byteOpReadsW.k_pin_at_11.arm1 => r11, c11
    pstep hW, byteOpReadsW.k_needs_name_9.arm1 => q11, d11
    obtain ⟨e11, hx11, f11, hS11⟩ := pinName P c11 d11 hS10 hx10
    replace e11 : (pinAt PIN_LIST).run a = _ := e11
    pstep hW, byteOpReadsW.k_pin_at_12.arm1 => r12, c12
    pstep hW, byteOpReadsW.k_needs_name_10.arm1 => q12, d12
    obtain ⟨e12, hx12, f12, hS12⟩ := pinName P c12 d12 hS11 hx11
    replace e12 : (pinAt PIN_LIST_NIL).run a = _ := e12
    pstep hW, byteOpReadsW.k_pin_at_13.arm1 => r13, c13
    replace hW := opt_some hW rfl
    obtain ⟨⟨q13, _⟩, d13, hW⟩ := hW
    obtain ⟨e13, hx13, f13, hS13⟩ := pinName P c13 d13 hS12 hx12
    replace e13 : (pinAt PIN_LIST_CONS).run a = _ := e13
    by_cases hG : c = rg.headD 0
    · rw [byteOpReadsW.k_needs_name_11.arm1 _ _ _ _ _ _ hG] at hW
      pstep hW, byteOpReadsW.k_pin_at_14.arm1 => r14, c14
      pstep hW, byteOpReadsW.k_needs_name_12.arm1 => q14, d14
      obtain ⟨e14, hx14, f14, hS14⟩ := pinName P c14 d14 hS13 hx13
      replace e14 : (pinAt PIN_BIT_VEC).run a = _ := e14
      pstep hW, byteOpReadsW.k_pin_at_15.arm1 => r15, c15
      pstep hW, byteOpReadsW.k_needs_name_13.arm1 => q15, d15
      obtain ⟨e15, hx15, f15, hS15⟩ := pinName P c15 d15 hS14 hx14
      replace e15 : (pinAt PIN_FIN).run a = _ := e15
      rw [byteOpReadsW.j1.arm1] at hW
      obtain ⟨-, e⟩ := Prod.mk.inj (Option.some.inj hW)
      rw [← e]
      refine ⟨[decI (r3.headD 0), decI (r4.headD 0), decI (r5.headD 0), decI (r6.headD 0), decI (r7.headD 0), decI (r8.headD 0), decI (r9.headD 0), decI (r10.headD 0), decI (r11.headD 0), decI (r12.headD 0), decI (r13.headD 0), decI (r14.headD 0), decI (r15.headD 0)], ?_, by simpa [NeedsSt.name] using hx15,
        f3.trans (f4.trans (f5.trans (f6.trans (f7.trans (f8.trans (f9.trans (f10.trans (f11.trans (f12.trans (f13.trans (f14.trans f15))))))))))), hS15⟩
      simp only [byteOpReads, natLitNames, pinNat, pinNatZero, pinNatSucc, pinByteArray, pinByteArrayMk, pinArray, pinArrayMk, pinUInt8,
    pinUInt8OfNat, pinList, pinListNil, pinListCons, pinString, pinStringOfByteArray,
    pinByteArrayIsValidUtf8, pinChar, pinUInt32, pinBitVec, pinFin, natBleName, pinNatBle, pinEq,
    boolName, pinBool, boolTrueName, pinBoolTrue, pinStringOfList, natAddName, pinNatAdd, natDivName,
    pinNatDiv, natModName, pinNatMod, pinListUtf8Encode, pinByteArraySize, pinByteArrayGetAsNat, StateT.run_bind, es, eg, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, except_ok_bind,
        StateT.run_pure, pure_bind, hb1, hb2, hA', ↓reduceIte, decide_eq_true hG, Bool.or_true] <;> rfl
    · rw [byteOpReadsW.k_needs_name_11.arm2 _ _ _ _ _ _ hG, byteOpReadsW.j1.arm1] at hW
      obtain ⟨-, e⟩ := Prod.mk.inj (Option.some.inj hW)
      rw [← e]
      refine ⟨[decI (r3.headD 0), decI (r4.headD 0), decI (r5.headD 0), decI (r6.headD 0), decI (r7.headD 0), decI (r8.headD 0), decI (r9.headD 0), decI (r10.headD 0), decI (r11.headD 0), decI (r12.headD 0), decI (r13.headD 0)], ?_, by simpa [NeedsSt.name] using hx13,
        f3.trans (f4.trans (f5.trans (f6.trans (f7.trans (f8.trans (f9.trans (f10.trans (f11.trans (f12.trans f13))))))))), hS13⟩
      simp only [byteOpReads, natLitNames, pinNat, pinNatZero, pinNatSucc, pinByteArray, pinByteArrayMk, pinArray, pinArrayMk, pinUInt8,
    pinUInt8OfNat, pinList, pinListNil, pinListCons, pinString, pinStringOfByteArray,
    pinByteArrayIsValidUtf8, pinChar, pinUInt32, pinBitVec, pinFin, natBleName, pinNatBle, pinEq,
    boolName, pinBool, boolTrueName, pinBoolTrue, pinStringOfList, natAddName, pinNatAdd, natDivName,
    pinNatDiv, natModName, pinNatMod, pinListUtf8Encode, pinByteArraySize, pinByteArrayGetAsNat, StateT.run_bind, es, eg, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, except_ok_bind,
        StateT.run_pure, pure_bind, hb1, hb2, hA', ↓reduceIte, decide_eq_false hG, Bool.false_eq_true,
        decide_eq_true (hA.resolve_right hG), Bool.true_or]
        <;> rfl
  · rw [byteOpReadsW.k_needs_name_3.arm2 _ _ _ _ _ _ _ hA] at hW
    have hA' : (decide (c = rs.headD 0) || decide (c = rg.headD 0)) = false := by simpa using hA
    pstep hW, byteOpReadsW.k_pin_at_16.arm1 => r16, c16
    pstep hW, byteOpReadsW.k_needs_name_14.arm1 => q16, d16
    obtain ⟨e16, hx16, f16, hS16⟩ := pinName P c16 d16 hS5 hx5
    replace e16 : (pinAt PIN_UINT8).run a = _ := e16
    pstep hW, byteOpReadsW.k_pin_at_17.arm1 => r17, c17
    pstep hW, byteOpReadsW.k_needs_name_15.arm1 => q17, d17
    obtain ⟨e17, hx17, f17, hS17⟩ := pinName P c17 d17 hS16 hx16
    replace e17 : (pinAt PIN_BIT_VEC).run a = _ := e17
    pstep hW, byteOpReadsW.k_pin_at_18.arm1 => r18, c18
    pstep hW, byteOpReadsW.k_needs_name_16.arm1 => q18, d18
    obtain ⟨e18, hx18, f18, hS18⟩ := pinName P c18 d18 hS17 hx17
    replace e18 : (pinAt PIN_FIN).run a = _ := e18
    pstep hW, byteOpReadsW.k_pin_at_19.arm1 => r19, c19
    pstep hW, byteOpReadsW.k_needs_name_17.arm1 => q19, d19
    obtain ⟨e19, hx19, f19, hS19⟩ := pinName P c19 d19 hS18 hx18
    replace e19 : (pinAt PIN_NAT_MOD).run a = _ := e19
    obtain ⟨-, e⟩ := Prod.mk.inj (Option.some.inj hW)
    rw [← e]
    refine ⟨[decI (r3.headD 0), decI (r4.headD 0), decI (r5.headD 0), decI (r16.headD 0), decI (r17.headD 0), decI (r18.headD 0), decI (r19.headD 0)], ?_, by simpa [NeedsSt.name] using hx19,
      f3.trans (f4.trans (f5.trans (f16.trans (f17.trans (f18.trans f19))))), hS19⟩
    simp only [byteOpReads, natLitNames, pinNat, pinNatZero, pinNatSucc, pinByteArray, pinByteArrayMk, pinArray, pinArrayMk, pinUInt8,
    pinUInt8OfNat, pinList, pinListNil, pinListCons, pinString, pinStringOfByteArray,
    pinByteArrayIsValidUtf8, pinChar, pinUInt32, pinBitVec, pinFin, natBleName, pinNatBle, pinEq,
    boolName, pinBool, boolTrueName, pinBoolTrue, pinStringOfList, natAddName, pinNatAdd, natDivName,
    pinNatDiv, natModName, pinNatMod, pinListUtf8Encode, pinByteArraySize, pinByteArrayGetAsNat, StateT.run_bind, es, eg, e3, e4, e5, e16, e17, e18, e19, except_ok_bind,
      StateT.run_pure, pure_bind, hb1, hb2, hA', ↓reduceIte, Bool.false_eq_true] <;> rfl

/-- `pin_footprint_lits`' last summand: `of_list_gate_has`, then `of_list_footprint`. -/
theorem pflJ2 {n : Nat} {m m' : Mem} {w : Word} {r : List Word} {x : NeedsSt}
    (hW : pinFootprintLitsW.j2 p n w m = some (r, m')) (hS : StageR vis fe m a) (hx : NdR m x)
    (hF : PinsFull m a.pins) (L : NeedsLitProg p) (hw : HW w) :
    ∃ ys, (∀ xs, (pflTail2 (decI w) xs).run a = .ok (xs ++ ys, a)) ∧ NdR m' ⟨x.seen, x.acc ++ ys⟩ ∧
      MemFrame ndA ndC m m' ∧ StageR vis fe m' a := by
  rw [pinFootprintLitsW.j2.arm1] at hW
  replace hW := opt_some hW rfl
  obtain ⟨⟨rg, _⟩, cg, hW⟩ := hW
  obtain ⟨s1, rfl, -, hg⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (olg_spec p P.of_list_gate_has P.pin_at n _ w) cg
  obtain ⟨hmg, -, hgi⟩ := olgW_iff hg
  dsimp only at hmg
  subst hmg
  have hc := contains_map_decI_iff (k := .name) (olWords_lt hF) hw
  by_cases h0 : rg.headD 0 ≠ 0
  · rw [pinFootprintLitsW.k_of_list_gate_has.arm1 _ _ _ _ _ h0] at hW
    pstep hW, pinFootprintLitsW.k_of_list_footprint.arm1 => ro, co
    rw [pinFootprintLitsW.j3.arm1] at hW
    obtain ⟨-, e⟩ := Prod.mk.inj (Option.some.inj hW)
    rw [← e]
    obtain ⟨ys, ey, hy, fy, hSy⟩ := ofListFootprint_ref P co hS hx hF L hw
    refine ⟨ys, fun xs => ?_, hy, fy, hSy⟩
    simp only [pflTail2, StateT.run_bind, ofListGateNames_run hF, except_ok_bind,
      hc.mpr (hgi.mp h0), ↓reduceIte, ey]
  · rw [pinFootprintLitsW.k_of_list_gate_has.arm2 _ _ _ _ _ (Classical.not_not.mp h0),
      pinFootprintLitsW.j3.arm1] at hW
    obtain ⟨-, e⟩ := Prod.mk.inj (Option.some.inj hW)
    rw [← e]
    refine ⟨[], fun xs => ?_, by simpa using hx, MemFrame.refl ndA ndC _, hS⟩
    have hn : ((olWords s1.mem).map (fun w => (decI w : NIdx))).contains (decI w) = false := by
      simpa using mt hc.mp (mt hgi.mpr h0)
    simp only [pflTail2, StateT.run_bind, ofListGateNames_run hF, except_ok_bind, hn,
      Bool.false_eq_true, ↓reduceIte, List.append_nil]; rfl

/-- `pin_footprint_lits` from `String`'s summand on: pin 5, `str_footprint`, then `pflJ2`. -/
theorem pflJ1 {n : Nat} {m m' : Mem} {w : Word} {r : List Word} {x : NeedsSt}
    (hW : pinFootprintLitsW.j1 p n w m = some (r, m')) (hS : StageR vis fe m a) (hx : NdR m x)
    (hF : PinsFull m a.pins) (L : NeedsLitProg p) (hw : HW w) :
    ∃ ys, (∀ xs, (pflTail1 (decI w) xs).run a = .ok (xs ++ ys, a)) ∧ NdR m' ⟨x.seen, x.acc ++ ys⟩ ∧
      MemFrame ndA ndC m m' ∧ StageR vis fe m' a := by
  rw [pinFootprintLitsW.j1.arm1] at hW
  replace hW := opt_some hW rfl
  obtain ⟨⟨rs, _⟩, cs, hW⟩ := hW
  obtain ⟨rfl, ws, es⟩ := pinCall P cs hS
  replace es : (pinAt PIN_STRING).run a = _ := es
  have hb : ((decI w : NIdx) == decI (rs.headD 0)) = decide (w = rs.headD 0) := decI_beq _ _ hw ws
  by_cases h0 : w = rs.headD 0
  · rw [pinFootprintLitsW.k_pin_at.arm1 _ _ _ _ _ h0] at hW
    pstep hW, pinFootprintLitsW.k_str_footprint.arm1 => rz, cz
    obtain ⟨zs, ez, hz, fz, hSz⟩ := strFootprint_ref P cz hS hx hF L
    obtain ⟨ys, ey, hy, fy, hSy⟩ := pflJ2 P hW hSz hz (hF.frame fz (by decide)) L hw
    refine ⟨zs ++ ys, fun xs => ?_, by simpa [List.append_assoc] using hy, fz.trans fy, hSy⟩
    simp only [pflTail1_eq, pinString, StateT.run_bind, es, except_ok_bind, hb, decide_eq_true h0,
      ↓reduceIte, ez]
    rw [ey, List.append_assoc]
  · rw [pinFootprintLitsW.k_pin_at.arm2 _ _ _ _ _ h0] at hW
    obtain ⟨ys, ey, hy, fy, hSy⟩ := pflJ2 P hW hS hx hF L hw
    refine ⟨ys, fun xs => ?_, hy, fy, hSy⟩
    simp only [pflTail1_eq, pinString, StateT.run_bind, es, except_ok_bind, hb, decide_eq_false h0,
      Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact ey xs

/-- **`pin_footprint_lits(w)` refines `pinFootprintLits`**: the byte array operations' reads,
`String`'s footprint, the old rule's names' footprints, pushed. -/
@[refines ConRon.Arena.pinFootprintLits]
theorem pinFootprintLits_ref {n : Nat} {m m' : Mem} {w : Word} {r : List Word} {x : NeedsSt}
    (hc : callW p n "pin_footprint_lits" [w] m = some (r, m')) (hS : StageR vis fe m a)
    (hx : NdR m x) (hF : PinsFull m a.pins) (L : NeedsLitProg p) (hw : HW w) (xs : List NIdx) :
    ∃ ys, (pinFootprintLits (decI w) xs).run a = .ok (xs ++ ys, a) ∧ NdR m' ⟨x.seen, x.acc ++ ys⟩ ∧
      MemFrame ndA ndC m m' ∧ StageR vis fe m' a := by
  obtain ⟨s', rfl, -, hW⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (pinFootprintLits_specW p L.pfl n _ w) hc
  rcases n with _ | n
  · rw [pinFootprintLitsW.eq_1] at hW; cases hW
  rw [pinFootprintLitsW.arm1] at hW
  replace hW := opt_some hW rfl
  obtain ⟨⟨rb, _⟩, cb, hW⟩ := hW
  obtain ⟨s1, rfl, -, hb⟩ := triple_of_callW (s₀ := ⟨m, Locals.init []⟩)
    (boh_spec p P.byte_op_has P.pin_at n _ w) cb
  obtain ⟨hmb, -, hbi⟩ := bohW_iff hb
  dsimp only at hmb
  subst hmb
  have hc := contains_map_decI_iff (k := .name) (boWords_lt hF) hw
  rw [pinFootprintLits_eq, StateT.run_bind, byteOpNames_run hF, except_ok_bind]
  by_cases h0 : rb.headD 0 ≠ 0
  · rw [pinFootprintLitsW.k_byte_op_has.arm1 _ _ _ _ _ h0] at hW
    pstep hW, pinFootprintLitsW.k_byte_op_reads.arm1 => rr, cr
    obtain ⟨zs, ez, hz, fz, hSz⟩ := byteOpReads_ref P cr hS hx L hw
    obtain ⟨ys, ey, hy, fy, hSy⟩ := pflJ1 P hW hSz hz (hF.frame fz (by decide)) L hw
    refine ⟨zs ++ ys, ?_, by simpa [List.append_assoc] using hy, fz.trans fy, hSy⟩
    simp only [hc.mpr (hbi.mp h0), ↓reduceIte, StateT.run_bind, ez, except_ok_bind,
      StateT.run_pure, pure_bind, nidxAppend, List.drop_zero, Nat.sub_zero, List.take_length]
    rw [ey, List.append_assoc]
  · rw [pinFootprintLitsW.k_byte_op_has.arm2 _ _ _ _ _ (Classical.not_not.mp h0)] at hW
    obtain ⟨ys, ey, hy, fy, hSy⟩ := pflJ1 P hW hS hx hF L hw
    have hn : ((boWords s1.mem).map (fun w => (decI w : NIdx))).contains (decI w) = false := by
      simpa using mt hc.mp (mt hbi.mpr h0)
    refine ⟨ys, ?_, hy, fy, hSy⟩
    simp only [hn, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_pure, pure_bind]
    exact ey xs

end steps

end L.Arena
