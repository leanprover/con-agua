module

public import ConAgua.Final.CompareTwinThr

@[expose] public section

/-!
# The sequential compared run's twin: the challenge has a model (lane compare2)

`TwinComparesAccepts` (`Final/CompareTwin.lean`): after the stages up to the challenge's index
build (`sI`), the solution's jobs run in order from `sI.worker` and end in `sJ`, and the
challenge's jobs (with the solution) run in order from `sJ`. It is the threaded run with one
worker (`TwinComparesAccepts.pooled`), so its conclusions are the threaded ones
(`Final/CompareTwinThr.lean`).
-/

namespace ConAgua.Final

open ConLeche

universe w

/-- **The challenge of a sequentially compared run has a model**: con-leche's
specification accepts the solution and the challenge with it, and the challenge's records have a
model in every set theory (`IsModel`). -/
theorem twinComparesAccepts_model (V : Type w) [SetTheory V] {bC bS : ByteArray}
    (h : TwinComparesAccepts bC bS) :
    ∃ (pins : List ConLeche.NatOpPinSet) (preC : ConLeche.Frontend.PreludeIx)
      (rcC rcS : ConLeche.Frontend.ParseResultD) (envS envC : ConLeche.Env),
      ConLeche.Frontend.parseChunks [bC] = .ok rcC ∧ ConLeche.Frontend.parseChunks [bS] = .ok rcS ∧
      ConLeche.checkDeclsPure config.toCheckConfig pins
        (ConLeche.Frontend.preparePrelude preC rcS.decls).toList = .ok envS ∧
      ConLeche.checkChallengePure config.toCheckConfig pins
        (ConLeche.Frontend.preparePrelude preC rcS.decls).toList
        (ConLeche.Frontend.preparePrelude preC rcC.decls).toList = .ok envC ∧
      ∃ model, IsModel V model (· ∈ constantsOf rcC.decls.toList) :=
  twinComparesAcceptsPooled_model V h.pooled

/-- **No `False` in the challenge of a sequentially compared run**: a challenge file that declares
a theorem of type `False` is not accepted, whatever the solution. -/
theorem twinComparesAccepts_no_False (V : Type w) [SetTheory V] {bC bS : ByteArray}
    (hfalse : jsonWithTheoremFalse [bC]) (h : TwinComparesAccepts bC bS) : False :=
  twinComparesAcceptsPooled_no_False V hfalse h.pooled

/-- info: 'ConAgua.Final.twinComparesAccepts_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms twinComparesAccepts_model

/-- info: 'ConAgua.Final.twinComparesAccepts_no_False' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms twinComparesAccepts_no_False

end ConAgua.Final
