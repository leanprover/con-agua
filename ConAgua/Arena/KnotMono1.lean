module

public import ConAgua.Arena.KnotMonoBase
import ConAgua.Arena.ConfigRun
import ConRon.Bridge.ExprOps.MemoSpecs

@[expose] public section

/-!
# The twin's store only grows (1): the walks, the readers, and the bodies up to the binder congruence

`L.Arena.KM.f` for the twin's monadic functions in dependency order, callees first (`smono_derive`,
`KnotMonoBase.lean`). The list is `coreKnot`'s reachable `AM` functions, post-order.
-/

open ConRon.Arena L.Arena

smono_derive ConRon.Arena.fail
smono_derive ConRon.Arena.view
smono_derive ConRon.Arena.viewApp
smono_derive ConRon.Arena.failDanglingE
smono_derive ConRon.Arena.getAppSpineGo
smono_derive ConRon.Arena.getAppSpine
smono_derive ConRon.Arena.getAppFn
smono_derive ConRon.Arena.getAppArgs
smono_derive ConRon.Arena.headAndArgs
smono_derive ConRon.Arena.viewBind
smono_derive ConRon.Arena.instLClear
smono_derive ConRon.Arena.derivedE
smono_derive ConRon.Arena.instListCutoff
smono_derive ConRon.Arena.viewBVar
smono_derive ConRon.Arena.internLamE
smono_derive ConRon.Arena.internForallEE
smono_derive ConRon.Arena.internNodeE
smono_derive ConRon.Arena.internE
smono_derive ConRon.Arena.internBVarE
smono_derive ConRon.Arena.viewProj
smono_derive ConRon.Arena.internProjE
smono_derive ConRon.Arena.viewLet
smono_derive ConRon.Arena.internLetEE
smono_derive ConRon.Arena.internBindE
smono_derive ConRon.Arena.internAppE
smono_derive ConRon.Arena.instantiateList
smono_derive ConRon.Arena.instLGet
smono_derive ConRon.Arena.instLSet
smono_derive ConRon.Arena.instantiateListGo
smono_derive ConRon.Arena.instantiateRevRange
smono_derive ConRon.Arena.instantiateListFast
smono_derive ConRon.Arena.mkAppNFrom
/-- `betaPeel` outside the loops (`opn = false`). -/
theorem L.Arena.KM.ConRon.Arena.betaPeel (t : EIdx) (s : Nat) (args : Array EIdx) (i : Nat) :
    SMono (betaPeel false t s args i) := by
  generalize h : args.size - i = k
  induction k generalizing t i with
  | zero => rw [_root_.ConRon.Arena.betaPeel]; simp only [instRevRangeAt_false]; smono_auto; omega
  | succ k ih =>
    rw [_root_.ConRon.Arena.betaPeel]; simp only [instRevRangeAt_false]; smono_auto; omega
smono_derive ConRon.Arena.internAppRebuilt
smono_derive ConRon.Arena.viewConst
smono_derive ConRon.Arena.viewLsLen
smono_derive ConRon.Arena.failDanglingLs
smono_derive ConRon.Arena.peelPis
smono_derive ConRon.Arena.piResult
smono_derive ConRon.Arena.viewLs
smono_derive ConRon.Arena.mkAppN
smono_derive ConRon.Arena.wscopedBGo
smono_derive ConRon.Arena.wscopedBFast
smono_derive ConRon.Arena.bvarBClear
smono_derive ConRon.Arena.bvarBGet
smono_derive ConRon.Arena.bvarBSet
smono_derive ConRon.Arena.bvarBoundGo
smono_derive ConRon.Arena.bvarBoundMemo
smono_derive ConRon.Arena.bvarB
smono_derive ConRon.Arena.looseBVarsBoundedFast
smono_derive ConRon.Arena.fvarLeavesGo
smono_derive ConRon.Arena.fvarLeavesFast
smono_derive ConRon.Arena.leavesSubGo
smono_derive ConRon.Arena.leafGuard
smono_derive ConRon.Arena.fabScopeOk
smono_derive ConRon.Arena.pinZeroLevel
smono_derive ConRon.Arena.zeroLevel
smono_derive ConRon.Arena.readLevelM
smono_derive ConRon.Arena.lvlEq?
smono_derive ConRon.Arena.proofIrrel
smono_derive ConRon.Arena.pinAt
smono_derive ConRon.Arena.viewSort
smono_derive ConRon.Arena.formerResSort
smono_derive ConRon.Arena.formerZ
smono_derive ConRon.Arena.readNameM
smono_derive ConRon.Arena.readNamesM
smono_derive ConRon.Arena.readLevelsM
smono_derive ConRon.Arena.formerNeverZero
smono_derive ConRon.Arena.instLPClear
smono_derive ConRon.Arena.instLPLGet
smono_derive ConRon.Arena.internLNode
smono_derive ConRon.Arena.internNNode
smono_derive ConRon.Arena.internName
smono_derive ConRon.Arena.internLevel
smono_derive ConRon.Arena.instLPLSet
smono_derive ConRon.Arena.substLMemoAt
smono_derive ConRon.Arena.internSortE
smono_derive ConRon.Arena.internRebuiltSort
smono_derive ConRon.Arena.instLPLsGet
smono_derive ConRon.Arena.internLevelList
smono_derive ConRon.Arena.internLsNode
smono_derive ConRon.Arena.internLevels
smono_derive ConRon.Arena.instLPLsSet
smono_derive ConRon.Arena.substLsMemoAt
smono_derive ConRon.Arena.internConstE
smono_derive ConRon.Arena.internRebuiltConst
smono_derive ConRon.Arena.instLPGet
smono_derive ConRon.Arena.internRebuiltProj
smono_derive ConRon.Arena.instLPSet
smono_derive ConRon.Arena.internRebuiltLetE
smono_derive ConRon.Arena.internRebuiltForallE
smono_derive ConRon.Arena.internRebuiltLam
smono_derive ConRon.Arena.internRebuiltApp
smono_derive ConRon.Arena.internFVarE
smono_derive ConRon.Arena.internRebuiltFVar
smono_derive ConRon.Arena.instLPGo
smono_derive ConRon.Arena.instLPFast
smono_derive ConRon.Arena.inst1Clear
smono_derive ConRon.Arena.instantiate1ArmBVar
smono_derive ConRon.Arena.inst1Get
smono_derive ConRon.Arena.inst1Set
smono_derive ConRon.Arena.instantiate1Go
smono_derive ConRon.Arena.instantiate1Fast
smono_derive ConRon.Arena.formerSortLoop
smono_derive ConRon.Arena.formerNeverZeroAt
smono_derive ConRon.Arena.projNodesGo
smono_derive ConRon.Arena.etaProjs
smono_derive ConRon.Arena.etaFabArgsE
smono_derive ConRon.Arena.ctorView
smono_derive ConRon.Arena.majorToCtorRescue
smono_derive ConRon.Arena.majorToCtor
smono_derive ConRon.Arena.pinNat
smono_derive ConRon.Arena.pinNatZero
smono_derive ConRon.Arena.pinNatSucc
smono_derive ConRon.Arena.pinString
smono_derive ConRon.Arena.pinStringOfList
smono_derive ConRon.Arena.pinList
smono_derive ConRon.Arena.pinListNil
smono_derive ConRon.Arena.pinListCons
smono_derive ConRon.Arena.pinChar
smono_derive ConRon.Arena.pinCharOfNat
smono_derive ConRon.Arena.pinEmptyLevels
smono_derive ConRon.Arena.emptyLevels
smono_derive ConRon.Arena.constE
smono_derive ConRon.Arena.strLitConsSpine
smono_derive ConRon.Arena.natLitToConstructor
smono_derive ConRon.Arena.litToCtorIfNat
smono_derive ConRon.Arena.viewLit
smono_derive ConRon.Arena.isNatSuccApp
smono_derive ConRon.Arena.numArgs
smono_derive ConRon.Arena.lamProj?
smono_derive ConRon.Arena.unwrapIdDefs
smono_derive ConRon.Arena.peelPisW
smono_derive ConRon.Arena.readLevel
smono_derive ConRon.Arena.residualPW
smono_derive ConRon.Arena.substPWAt
smono_derive ConRon.Arena.binderDom
smono_derive ConRon.Arena.headTypePW
smono_derive ConRon.Arena.typeSortPWGo
smono_derive ConRon.Arena.typeSortPW
smono_derive ConRon.Arena.headProofPW
smono_derive ConRon.Arena.proofPW
smono_derive ConRon.Arena.notProofFast
smono_derive ConRon.Arena.isProofFast
smono_derive ConRon.Arena.isPropType
smono_derive ConRon.Arena.prepareMajorWhnf
smono_derive ConRon.Arena.majorIsProof
smono_derive ConRon.Arena.prepareMajorProof
smono_derive ConRon.Arena.prepareMajor
smono_derive ConRon.Arena.lamBody
smono_derive ConRon.Arena.liftGet
smono_derive ConRon.Arena.liftSet
smono_derive ConRon.Arena.liftClear
smono_derive ConRon.Arena.addWord
smono_derive ConRon.Arena.prefixNodeB
smono_derive ConRon.Arena.foldPrefixGo
smono_derive ConRon.Arena.foldPrefixFast
smono_derive ConRon.Arena.dropArgs
smono_derive ConRon.Arena.ruleBodyAt
smono_derive ConRon.Arena.substLevelsAt
smono_derive ConRon.Arena.substParamLevels
smono_derive ConRon.Arena.recFireLevels
smono_derive ConRon.Arena.viewConstName
smono_derive ConRon.Arena.iotaCase3At
smono_derive ConRon.Arena.lvlsEq?
smono_derive ConRon.Arena.instSpine
smono_derive ConRon.Arena.instSpinePins
smono_derive ConRon.Arena.recFireArgs
smono_derive ConRon.Arena.defEqList
smono_derive ConRon.Arena.constTyAt
smono_derive ConRon.Arena.iotaCertsFullAux
smono_derive ConRon.Arena.iotaCertsFull
smono_derive ConRon.Arena.piResidual
smono_derive ConRon.Arena.iotaIndexOk
/-- `markHyps` with the switch off does nothing (`markHyps_off`). -/
theorem L.Arena.KM.ConRon.Arena.markHyps (c cj : NIdx) (e : EIdx) : SMono (markHyps c cj e) := by
  unfold SMono; intro a r a' hl h
  rw [markHyps_off hl] at h; cases h; exact SExt.refl _
smono_derive ConRon.Arena.iotaRecAt
smono_derive ConRon.Arena.whnfAppIota
smono_derive ConRon.Arena.whnfApp
smono_derive ConRon.Arena.teleArityOk
smono_derive ConRon.Arena.projCert
smono_derive ConRon.Arena.projCertAt
smono_derive ConRon.Arena.pinStringOfByteArray
smono_derive ConRon.Arena.strTableOk
smono_derive ConRon.Arena.pinByteArray
smono_derive ConRon.Arena.pinByteArrayMk
smono_derive ConRon.Arena.byteTableOk
smono_derive ConRon.Arena.pinUInt8
smono_derive ConRon.Arena.pinUInt8OfNat
smono_derive ConRon.Arena.pinArrayMk
smono_derive ConRon.Arena.constEZero
smono_derive ConRon.Arena.byteLitConsSpine
smono_derive ConRon.Arena.byteLitData
smono_derive ConRon.Arena.litProj?
smono_derive ConRon.Arena.reduceProjCore
smono_derive ConRon.Arena.whnfCoreStepProj
smono_derive ConRon.Arena.whnfStuck
smono_derive ConRon.Arena.whnfCoreStepApp
smono_derive ConRon.Arena.whnfCoreStep
smono_derive ConRon.Arena.whnfCoreCheapSet
smono_derive ConRon.Arena.whnfCoreSet
smono_derive ConRon.Arena.whnfCoreStoreKeys
smono_derive ConRon.Arena.whnfCoreStoreCheapKeys
smono_derive ConRon.Arena.whnfCoreStoreChain
smono_derive ConRon.Arena.whnfCoreLookup
smono_derive ConRon.Arena.whnfCoreLookupAt
smono_derive ConRon.Arena.whnfCoreLoop
smono_derive ConRon.Arena.whnfCoreBody
smono_derive ConRon.Arena.rawNatLit?
smono_derive ConRon.Arena.pinNatAdd
smono_derive ConRon.Arena.natAddName
smono_derive ConRon.Arena.pinNatSub
smono_derive ConRon.Arena.natSubName
smono_derive ConRon.Arena.pinNatMul
smono_derive ConRon.Arena.natMulName
smono_derive ConRon.Arena.pinNatPow
smono_derive ConRon.Arena.natPowName
smono_derive ConRon.Arena.pinNatBeq
smono_derive ConRon.Arena.natBeqName
smono_derive ConRon.Arena.pinNatBle
smono_derive ConRon.Arena.natBleName
smono_derive ConRon.Arena.pinNatDiv
smono_derive ConRon.Arena.natDivName
smono_derive ConRon.Arena.pinNatMod
smono_derive ConRon.Arena.natModName
smono_derive ConRon.Arena.pinNatGcd
smono_derive ConRon.Arena.natGcdName
smono_derive ConRon.Arena.pinNatLand
smono_derive ConRon.Arena.natLandName
smono_derive ConRon.Arena.pinNatLor
smono_derive ConRon.Arena.natLorName
smono_derive ConRon.Arena.pinNatXor
smono_derive ConRon.Arena.natXorName
smono_derive ConRon.Arena.pinNatShiftLeft
smono_derive ConRon.Arena.natShiftLeftName
smono_derive ConRon.Arena.pinNatShiftRight
smono_derive ConRon.Arena.natShiftRightName
smono_derive ConRon.Arena.natBinOpOfName?
smono_derive ConRon.Arena.pinNatPred
smono_derive ConRon.Arena.natPredName
smono_derive ConRon.Arena.pinBoolTrue
smono_derive ConRon.Arena.boolTrueName
smono_derive ConRon.Arena.pinBoolFalse
smono_derive ConRon.Arena.boolFalseName
smono_derive ConRon.Arena.maxNatSizeM
smono_derive ConRon.Arena.natSizeRefused
smono_derive ConRon.Arena.litNatSized
smono_derive ConRon.Arena.powRefused
smono_derive ConRon.Arena.powGuard
smono_derive ConRon.Arena.shiftLeftRefused
smono_derive ConRon.Arena.shiftLeftGuard
smono_derive ConRon.Arena.natBinOpResult
/-- `whnfArg` outside the loops (`spd = false`), and the functions that hand `spd` on. -/
theorem L.Arena.KM.ConRon.Arena.whnfArg (r : CoreFnsA) (fe : IFEnv) (d : Nat) (e : EIdx)
    (hR : RecSMono r) : SMono (whnfArg r fe false d e) := hR.whnf d e
theorem L.Arena.KM.ConRon.Arena.reduceNatByteSize (r : CoreFnsA) (fe : IFEnv) (d : Nat) (b : EIdx)
    (hR : RecSMono r) : SMono (reduceNatByteSize r fe false d b) := by
  unfold _root_.ConRon.Arena.reduceNatByteSize; smono_auto
theorem L.Arena.KM.ConRon.Arena.reduceNatByteGet (r : CoreFnsA) (fe : IFEnv) (d : Nat) (a b : EIdx)
    (hR : RecSMono r) : SMono (reduceNatByteGet r fe false d a b) := by
  unfold _root_.ConRon.Arena.reduceNatByteGet; smono_auto
theorem L.Arena.KM.ConRon.Arena.reduceNat (r : CoreFnsA) (fe : IFEnv) (d : Nat) (e : EIdx)
    (hR : RecSMono r) : SMono (reduceNat r fe false d e) := by
  unfold _root_.ConRon.Arena.reduceNat; smono_auto
smono_derive ConRon.Arena.constValAt
smono_derive ConRon.Arena.lamsUpto
smono_derive ConRon.Arena.mkAppRange
smono_derive ConRon.Arena.headBeta
smono_derive ConRon.Arena.headRedex
smono_derive ConRon.Arena.isOpen
smono_derive ConRon.Arena.prefixOpen
smono_derive ConRon.Arena.constBodyAt
smono_derive ConRon.Arena.unfoldDefinitionAt
smono_derive ConRon.Arena.unfoldDefinition
smono_derive ConRon.Arena.whnfStep
smono_derive ConRon.Arena.whnfLoop
smono_derive ConRon.Arena.whnfBody
/-- `whnfTop` with the switch off is `whnfBody` (`whnfTop_off`). -/
theorem L.Arena.KM.ConRon.Arena.whnfTop (r : CoreFnsA) (fe : IFEnv) (d : Nat) (e : EIdx)
    (hR : RecSMono r) : SMono (whnfTop r fe d e) := by
  unfold SMono; intro a x a' hl h
  rw [whnfTop_off hl] at h
  exact (L.Arena.KM.ConRon.Arena.whnfBody r fe d e hR).run hl h
smono_derive ConRon.Arena.whnfSet
smono_derive ConRon.Arena.pinSorryAx
smono_derive ConRon.Arena.unknownConstError
smono_derive ConRon.Arena.ensureSort
smono_derive ConRon.Arena.inferPisOut
smono_derive ConRon.Arena.inferPisLeaf
smono_derive ConRon.Arena.inferPis
smono_derive ConRon.Arena.inferForall
smono_derive ConRon.Arena.abs1Clear
smono_derive ConRon.Arena.fvarBClear
smono_derive ConRon.Arena.fvarBGet
smono_derive ConRon.Arena.fvarBSet
smono_derive ConRon.Arena.fvarRangeGo
smono_derive ConRon.Arena.fvarRangeMemo
smono_derive ConRon.Arena.fvarB
smono_derive ConRon.Arena.viewFVarIdx
smono_derive ConRon.Arena.absRangeArmFVar
smono_derive ConRon.Arena.abs1Get
smono_derive ConRon.Arena.abs1Set
smono_derive ConRon.Arena.internRebuiltBind
smono_derive ConRon.Arena.abstractRangeGo
smono_derive ConRon.Arena.abstractRangeFast
smono_derive ConRon.Arena.inferLamsOut
smono_derive ConRon.Arena.inferLamsLeaf
smono_derive ConRon.Arena.inferLams
smono_derive ConRon.Arena.inferLam
smono_derive ConRon.Arena.pinEagerReduce
smono_derive ConRon.Arena.eagerReduceName
smono_derive ConRon.Arena.isEagerReduce
smono_derive ConRon.Arena.defeqArg
smono_derive ConRon.Arena.inferSpine
smono_derive ConRon.Arena.inferApp
smono_derive ConRon.Arena.projGuardSort
smono_derive ConRon.Arena.openPisRawGo
smono_derive ConRon.Arena.openPisAtFvars
smono_derive ConRon.Arena.openPisAtFvarsF
smono_derive ConRon.Arena.viewFVarTy
smono_derive ConRon.Arena.fvarTypeD
smono_derive ConRon.Arena.stripPis
smono_derive ConRon.Arena.hasLooseBVarBGo
smono_derive ConRon.Arena.hasLooseBVarBFast
smono_derive ConRon.Arena.structUsedLater
smono_derive ConRon.Arena.hasLooseBVarInGo
smono_derive ConRon.Arena.hasLooseBVarIn
smono_derive ConRon.Arena.projGuardRowsGo
smono_derive ConRon.Arena.projGuardFast
smono_derive ConRon.Arena.projGuardRowsAt
smono_derive ConRon.Arena.projGuardRows
smono_derive ConRon.Arena.checkGuardRows
smono_derive ConRon.Arena.checkProjGuard
smono_derive ConRon.Arena.IProjEntry.typeAt
smono_derive ConRon.Arena.inferProj
smono_derive ConRon.Arena.inferBody
smono_derive ConRon.Arena.inferSet
smono_derive ConRon.Arena.hasFvarFast
