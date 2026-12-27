module

public import ConRon.Arena.Core

@[expose] public section

/-!
# The twin at con-agua's configuration

con-ron's core and checker read two switches of the configuration in the pin table (`PinsCfg`,
`Config.lean`), and con-agua runs with both off.

**The partial evaluation of loops.** con-ron's core notices loops at two places, both behind the
switch `Pins.loopPartialEval`: an ι step records the induction hypotheses it produced (`markHyps`),
and `whnf` enters its loop's own function family (`whnfTop`). con-agua runs with the switch off (`ConAgua.config`), so the first does nothing
and the second is `whnfBody`: L has neither the tables nor the family. Two functions the family
shares with the rest take an argument that says who calls (`reduceNat`'s `spd`, `betaPeel`'s `opn`);
L is the code at `false`.

**Allowed axioms.** `checkOtherAxiom` and `declConstantsAxiom` ask whether the run installs the
axioms its input declares (`allowAxiomsM`): it does not, and L has the other branch only.
-/

namespace L.Arena

open ConRon.Arena

/-- **No loop is recorded** with the switch off. -/
theorem markHyps_off {a : AState} (h : a.pins.loopPartialEval = false) (c cj : NIdx) (e : EIdx) :
    (markHyps c cj e).run a = .ok ((), a) := by
  simp only [markHyps, StateT.run_bind, StateT.run_get, pure_bind, h, Bool.false_eq_true, ite_false]
  rfl

/-- **`whnf`'s body is the plain one** with the switch off. -/
theorem whnfTop_off {a : AState} (h : a.pins.loopPartialEval = false) (r : CoreFnsA) (fe : IFEnv)
    (d : Nat) (e : EIdx) : (whnfTop r fe d e).run a = (whnfBody r fe d e).run a := by
  simp only [whnfTop, StateT.run_bind, StateT.run_get, pure_bind, h, Bool.false_eq_true, ite_false]

/-- Outside a loop an argument is head-normalised by the plain `whnf`. -/
theorem whnfArg_false (r : CoreFnsA) (fe : IFEnv) (d : Nat) (e : EIdx) :
    whnfArg r fe false d e = r.whnf d e := rfl

/-- Outside a loop the peeled arguments are substituted as they are (nothing is lifted). -/
theorem instRevRangeAt_false (t : EIdx) (args : Array EIdx) (s i : Nat) :
    instRevRangeAt false t args s i = instantiateRevRange coreWalkFuel t args s i 0 := rfl

/-- **No axiom of the input is installed** with the switch off. -/
theorem allowAxiomsM_off {a : AState} (h : a.pins.allowAxioms = false) :
    allowAxiomsM.run a = .ok (false, a) := by
  rw [← h]; rfl

end L.Arena
