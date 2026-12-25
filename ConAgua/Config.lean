module

public import ConLeche.Cached.Config
public import ConRon.Arena.Monad

@[expose] public section

/-!
# The one configuration con-agua checks with

con-leche and con-ron take a configuration (`ConLeche.Cached.Config`), set by command line options.
con-agua takes no such options and always checks with `ConAgua.config`. The final statements about
the twin name it.

The twin keeps the configuration in its pin table, where `internAllPins` writes it once
(`withConfig`); `PinsCfg` says it is there.
-/

namespace ConAgua

/-- **The configuration con-agua checks with**: verified, `Nat` literals up to 128 MiB, no partial
evaluation of loops, no non-standard axioms. It differs from the default of con-leche and con-ron
in the loops only (`--no-loop-partial-evaluation` there). -/
def config : ConLeche.Cached.Config where
  mode := .verified
  maxNatSize := ConLeche.Cached.maxNatSizeDefault
  loopPartialEval := false
  allowAxioms := false

/-- The state with the configuration written to the pin table, as `internAllPins` starts. -/
def withConfig (a : ConRon.Arena.AState) : ConRon.Arena.AState :=
  { a with pins := { a.pins with
      maxNatSize := config.maxNatSize, allowAxioms := config.allowAxioms
      loopPartialEval := config.loopPartialEval } }

/-- **The pin table holds the configuration** `config`. -/
structure PinsCfg (p : ConRon.Arena.Pins) : Prop where
  max : p.maxNatSize = ConLeche.Cached.maxNatSizeDefault
  axioms : p.allowAxioms = false
  loops : p.loopPartialEval = false

theorem PinsCfg.withConfig (a : ConRon.Arena.AState) : PinsCfg (withConfig a).pins :=
  ⟨rfl, rfl, rfl⟩

theorem PinsCfg.withConfig_eq {a : ConRon.Arena.AState} (h : PinsCfg a.pins) :
    ConAgua.withConfig a = a := by
  obtain ⟨st, me, ca, ⟨n, r, e, z, s, mx, al, lo⟩⟩ := a
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

end ConAgua
