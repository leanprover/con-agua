module

public import ConAgua.L.Semantics

@[expose] public section

/-!
# A program that refines another

A backend compiles `q`, the program after the L → L passes (the inliner, `ConAgua/L/Inline.lean`);
the final theorems speak of `p`, the program as written. `Refines q p`: a run of `q` with fuel `N`
that does not run out of fuel is a run of `p` with fuel `N + abiInl` (the same results and memory,
or the same error), and `q` has `p`'s functions with their parameter counts. The x64 compiler's
theorem for such a `q` is `compile_correct_frame_ref` (`ConAgua/Compiler/MainRef.lean`).
-/

namespace L

/-- The rounds of inlining before the code generator (`L/Inline.lean`): a run of the inlined
program with fuel `n` is a run of the program with fuel `n + abiInl`. -/
def abiInl : Nat := 1

/-- **`q` refines `p`** (fuel `abiInl` apart). -/
structure Refines (q p : Prog) : Prop where
  run : ∀ N f vs m r, L.run q N f vs m = r → r ≠ .error .outOfFuel → L.run p (N + abiInl) f vs m = r
  lookup : ∀ f fd, p.lookup f = some fd → ∃ fd', q.lookup f = some fd' ∧ fd'.nparams = fd.nparams

end L
