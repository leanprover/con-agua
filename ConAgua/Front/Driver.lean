module

meta import ConAgua.L.Semantics
public import ConAgua.L.Notation
public import ConAgua.Arena.Pool
import ConAgua.Census.Attr
public import ConAgua.Arena.Reasons
meta import ConAgua.Arena.Reasons
import ConAgua.L.GrindAttr
import Std.Tactic.BVDecide.Normalize.Prop
import Std.WP.Tactic
import Std.WP.Triple.SpecLemmas
public import ConAgua.Layout

@[expose] public section

/-!
# The whole-buffer driver: `front_run()`

`front_run()` is `front_init()` and then `front_line(i)` from `i = 0` while `i` is inside the
input, as con-ron's `parseBytes` runs `feedChunk` over a whole buffer and then `applyFinalLine` on
the tail: `0` when every line applied, else the number of the first line that did not scan (a
line `front_line` cannot apply aborts the run). A line with a string that is no `String`, or with a
byte array literal that is no hexadecimal pairs, aborts with a reject, as the twin's `scanErrToError`
makes that failure `.invalid`. A last line without a newline is applied by
`front_line` itself (its `next` is `0`), where `feedChunk` leaves it as the tail and
`applyFinalLine` applies it.

Its model and refinement, both outcomes, are `frontRunE` and `frontRun_ref`
(`ConAgua.Front.FrontRunRef`).
-/

set_option experimental.vcgen true

open Std.WP
open scoped Lean.Order

namespace L.Front

open L.Arena (POOL R_STRING_IS_NOT R_STRING_ESCAPES_A R_MALFORMED_BYTEARRAYVAL)

def runLoop : Stmt := lblk (i, ok, nx, ln, f) {
  while i < len(IN0.u8) {
    f := 0;
    if ln == 0 { f := 1 };
    (ok, nx) := call front_line(i, f);
    ln += 1;
    if ok == 0 { return ln };
    if ok == 2 {
      if nx == 18446744073709551615 { abort R_STRING_IS_NOT };
      if nx == 18446744073709551614 { abort R_STRING_ESCAPES_A };
      abort R_MALFORMED_BYTEARRAYVAL
    };
    if nx == 0 { return 0 };
    if nx <= i { return ln };
    i := nx
  }
}

/-- con-ron: ConRon/Arena/Frontend/ExportC.lean:625-638 ConRon.Arena.Frontend.parseBytes -/
-- con-ron: ConRon/Arena/Frontend/ExportC.lean:559-570 ConRon.Arena.Frontend.scanErrToError
-- con-ron: CHANGED since fabfc09b — `ConRon.Arena.Frontend.scanErrToError` changed; re-check the L code and its proofs, then delete this line
-- con-ron: ConRon/Arena/Frontend/ExportC.lean:584-613 ConRon.Arena.Frontend.feedChunk
-- con-ron: ConRon/Arena/Frontend/ExportC.lean:572-582 ConRon.Arena.Frontend.applyFinalLine
@[no_expose, l_impl ConRon.Arena.Frontend.parseBytes ConRon.Arena.Frontend.feedChunk
  ConRon.Arena.Frontend.applyFinalLine ConRon.Arena.Frontend.scanErrToError]
def frontRun : FunDecl := lfn () locals (i, ok, nx, ln, f) {
  ok := call front_init();
  ⟪runLoop⟫;
  return 0
}

end L.Front
