module

public import ConAgua.Checker.Prog
public import ConAgua.Rom.Stage
public import ConAgua.L.NameTree
import ConAgua.L.WriteSetSplit
public import ConAgua.Arena.LevelIntern
public import ConAgua.Arena.LevelSubstLP
meta import ConAgua.Checker.Prog
meta import ConAgua.Rom.Stage
meta import ConAgua.L.NameTree
meta import ConAgua.L.WriteSetSplit
meta import ConAgua.Arena.LevelIntern
meta import ConAgua.Arena.LevelSubstLP
import all ConAgua.Arena.Abs1
import all ConAgua.Arena.AppStore
import all ConAgua.Arena.ArRange
import all ConAgua.Arena.ArRangeSpec
import all ConAgua.Arena.BVarStore
import all ConAgua.Arena.BvarB
import all ConAgua.Arena.CheckerL
import all ConAgua.Arena.ConsLib
import all ConAgua.Arena.ConsPresize
import all ConAgua.Arena.ConstStore
import all ConAgua.Arena.ConstsResolveF
import all ConAgua.Arena.CoreCaches
import all ConAgua.Arena.CoreLevels
import all ConAgua.Arena.DeclApd
import all ConAgua.Arena.DeclArms
import all ConAgua.Arena.DeclArmsCanon
import all ConAgua.Arena.DeclArmsNat
import all ConAgua.Arena.DeclStep
import all ConAgua.Arena.DefEq
import all ConAgua.Arena.Env
import all ConAgua.Arena.ExprMk
import all ConAgua.Arena.FVarRange
import all ConAgua.Arena.FVarStore
import all ConAgua.Arena.ForallStore
import all ConAgua.Arena.Freeze
import all ConAgua.Arena.HasFvar
import all ConAgua.Arena.ImaxStore
import all ConAgua.Arena.IndIface
import all ConAgua.Arena.IndInstall
import all ConAgua.Arena.IndParts
import all ConAgua.Arena.IotaFrame
import all ConAgua.Arena.IotaRel
import all ConAgua.Arena.JustifyIface
import all ConAgua.Arena.Needs
import all ConAgua.Arena.Justify
import all ConAgua.Arena.JustifySide
import all ConAgua.Checker.CompareEntry
import all ConAgua.Arena.FreezeCmp
import all ConAgua.Checker.CmpSeqEntry
import all ConAgua.Arena.IndPos
import all ConAgua.Arena.IndPos2
import all ConAgua.Arena.IndSum
import all ConAgua.Arena.Infer
import all ConAgua.Arena.InferFieldSort
import all ConAgua.Arena.Inst1
import all ConAgua.Arena.Inst1Spec
import all ConAgua.Arena.InstLP
import all ConAgua.Arena.InstList
import all ConAgua.Arena.InstListSpec
import all ConAgua.Arena.Knot
import all ConAgua.Arena.LamStore
import all ConAgua.Arena.LetStore
import all ConAgua.Arena.LevelApd
import all ConAgua.Arena.LevelEquiv
import all ConAgua.Arena.LevelHeap
import all ConAgua.Arena.LevelIntern
import all ConAgua.Arena.LevelNorm
import all ConAgua.Arena.LevelFlat
import all ConAgua.Arena.LevelNormGo
import all ConAgua.Arena.LevelNz
import all ConAgua.Arena.LevelStore
import all ConAgua.Arena.LevelSubstL
import all ConAgua.Arena.LevelSubstLP
import all ConAgua.Arena.LevelZero
import all ConAgua.Arena.FoldL
import all ConAgua.Arena.LiftL
import all ConAgua.Arena.LsStore
import all ConAgua.Arena.MaxStore
import all ConAgua.Arena.MemoLib
import all ConAgua.Arena.NAnonStore
import all ConAgua.Arena.NNumStore
import all ConAgua.Arena.NStrStore
import all ConAgua.Arena.NatAdd
import all ConAgua.Arena.NatLeaf
import all ConAgua.Arena.NatArms
import all ConAgua.Arena.NatBits
import all ConAgua.Arena.NatCmp
import all ConAgua.Arena.NatDiv
import all ConAgua.Arena.NatDivKstep
import all ConAgua.Arena.NatDivSubmul
import all ConAgua.Arena.NatDivWord
import all ConAgua.Arena.NatGcd
import all ConAgua.Arena.NatMul
import all ConAgua.Arena.NatPow
import all ConAgua.Arena.NatShl
import all ConAgua.Arena.NatShr
import all ConAgua.Arena.NatSub
import all ConAgua.Arena.ParamStore
import all ConAgua.Arena.Pins
import all ConAgua.Arena.ProjStore
import all ConAgua.Arena.PropRead
import all ConAgua.Arena.RecCheck
import all ConAgua.Arena.RecClass
import all ConAgua.Arena.RecGen
import all ConAgua.Arena.Refine
import all ConAgua.Arena.Rom
import all ConAgua.Arena.RomExpr
import all ConAgua.Arena.RomItems
import all ConAgua.Arena.RomLevel
import all ConAgua.Arena.RomLevels
import all ConAgua.Arena.RomPins
import all ConAgua.Arena.Scratch
import all ConAgua.Arena.SortStore
import all ConAgua.Arena.Store
import all ConAgua.Arena.StrLit
import all ConAgua.Arena.StripTele
import all ConAgua.Arena.StubInd
import all ConAgua.Arena.StubNames
import all ConAgua.Arena.TeleLift
import all ConAgua.Arena.Walk
import all ConAgua.Arena.WalkLeaves
import all ConAgua.Arena.WalkLift
import all ConAgua.Arena.WalkScope
import all ConAgua.Arena.WhnfCore
import all ConAgua.Arena.WhnfDelta
import all ConAgua.Arena.WhnfEntry
import all ConAgua.Arena.WhnfIota
import all ConAgua.Arena.WhnfIotaRec
import all ConAgua.Arena.WhnfM2C
import all ConAgua.Arena.WhnfProj
import all ConAgua.Arena.WhnfSpineArgs
import all ConAgua.Arena.WhnfSpineRefine
import all ConAgua.Arena.ZeroStore
import all ConAgua.Checker.Entry
import all ConAgua.Checker.Hoist
import all ConAgua.Checker.Prelude
import all ConAgua.Checker.SorryUse
import all ConAgua.Checker.Presize
import all ConAgua.Front.Apply
import all ConAgua.Front.ApplyDecl
import all ConAgua.Front.ApplyExpr
import all ConAgua.Front.Driver
import all ConAgua.Front.Fields
import all ConAgua.Front.FieldsDecl
import all ConAgua.Front.IdTable
import all ConAgua.Front.IndApply
import all ConAgua.Front.IndFields
import all ConAgua.Front.Line
import all ConAgua.Front.LineRec
import all ConAgua.Front.NatDec
import all ConAgua.Front.Unescape
import all ConAgua.L.Examples
import all ConAgua.Rom.CIRead
import all ConAgua.Rom.CIConst
import all ConAgua.Rom.PinRead
import all ConAgua.Scan.Key
import all ConAgua.Scan.Leaves
import all ConAgua.Scan.Lit
import all ConAgua.Scan.Member
import all ConAgua.Scan.Records
import all ConAgua.Scan.Str
import all ConAgua.Scan.Utf8
import all ConAgua.Scan.Values
import all ConAgua.Arena.BasisL
import all ConAgua.Arena.IndDeclConsts
import all ConAgua.Arena.IndStream
import all ConAgua.Arena.Prelude
import all ConAgua.Arena.RomCI
import all ConAgua.Rom.PinReadSpec
import all ConAgua.Scan.Line
import all ConAgua.Scan.Esc
import all ConAgua.Scan.Skip
import all ConAgua.Arena.NatSized
import all ConAgua.Arena.DeclArmsByte
import all ConAgua.Arena.DeclArmsStr
import all ConAgua.Arena.LitProj

@[expose] public section

/-!
# The checker's program under the pin-data substitution: the tools (lane `pipeline`)

`checkerProg` has no `st8` at all (so none to `PB`), and a function of it that reads no pin data
is unchanged by `Prog.subPB bs` (`lookup_subPB_noPB`). The lookups themselves are one `rfl` each
(`RomProgA.lean`, `RomProgB.lean`); `RomProg.lean` assembles the ROM stages' program hypotheses.
-/

namespace L.Checker

open L L.Rom L.Arena

/-- Every function of `checkerProg` is free of byte stores (one kernel check per chunk). -/
prog_all checkerProg_noSt8_all : checkerProg (fun x => x.2.body.noSt8)

/-- No function of `checkerProg` stores to `PB` (one kernel check per chunk). -/
prog_all checkerProg_noSt8PB_all : checkerProg (fun x => x.2.body.noSt8PB)

theorem checkerProg_noSt8 : Prog.noSt8 checkerProg = true := by
  unfold Prog.noSt8; exact List.all_eq_true.2 checkerProg_noSt8_all

/-- **`checkerProg` never stores to the pin-data buffer.** -/
theorem checkerProg_noSt8PB : Prog.noSt8PB checkerProg = true := by
  unfold Prog.noSt8PB; exact List.all_eq_true.2 checkerProg_noSt8PB_all

theorem _root_.L.Stmt.noSt8_subPB (bs : List UInt8) (s : Stmt) : (s.subPB bs).noSt8 = s.noSt8 := by
  induction s <;> simp_all [Stmt.subPB, Stmt.noSt8]

theorem _root_.L.Prog.noSt8_subPB (bs : List UInt8) (p : Prog) : (Prog.subPB bs p).noSt8 = p.noSt8 := by
  simp only [Prog.noSt8, Prog.subPB, List.all_map]
  congr 1; funext d; simp [FunDecl.subPB, Stmt.noSt8_subPB]

theorem checkerProg_subPB_noSt8 (bs : List UInt8) : (Prog.subPB bs checkerProg).noSt8 = true := by
  rw [Prog.noSt8_subPB]; exact checkerProg_noSt8

/-- A function of `checkerProg` that reads no pin data, in the substituted program. -/
theorem lkN (bs : List UInt8) {f : FnName} {fd : FunDecl} (h : checkerProg.lookup f = some fd)
    (hn : fd.body.noPB = true) : (Prog.subPB bs checkerProg).lookup f = some fd :=
  lookup_subPB_noPB bs h hn

/-- A pin-data reader of `checkerProg`, in the substituted program. -/
theorem lkR (bs : List UInt8) {f : FnName} {fd g : FunDecl} (h : checkerProg.lookup f = some fd)
    (he : fd.subPB bs = g) : (Prog.subPB bs checkerProg).lookup f = some g := by
  rw [lookup_subPB, h, ← he]; rfl

end L.Checker
