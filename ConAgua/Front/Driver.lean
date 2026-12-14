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
the tail: `0` when every line applied (a line `front_line` cannot apply aborts the run). A line that
does not scan aborts with a reject, as the twin's `scanErrToError` makes every scan failure
`.invalid` (con-leche task #673): with its own message for a string that is no `String` and a byte
array literal that is no hexadecimal pairs, else `R_A_LINE_NOT`. A line that scans to a position at
or before its own start returns its number: the progress guard of `feedChunk`, the twin's
`.internal`, which no input reaches. A last line without a newline is applied by `front_line`
itself (its `next` is `0`), where `feedChunk` leaves it as the tail and `applyFinalLine` applies it
(read in place or from a copy: the same verdict, `ChunkBridge.lean`).

Its model and refinement, both outcomes, are `frontRunE` and `frontRun_ref`
(`ConAgua.Front.FrontRunRef`).
-/

set_option experimental.vcgen true

open Std.WP
open scoped Lean.Order

namespace L.Front

open L.Arena (POOL R_STRING_IS_NOT R_STRING_ESCAPES_A R_MALFORMED_BYTEARRAYVAL R_A_LINE_NOT)

def runLoop : Stmt := lblk (i, ok, nx, ln, f) {
  while i < len(IN0.u8) {
    f := 0;
    if ln == 0 { f := 1 };
    (ok, nx) := call front_line(i, f);
    ln += 1;
    if ok == 0 { abort R_A_LINE_NOT };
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

/-- con-ron: ConRon/Arena/Frontend/ExportC.lean:624-637 ConRon.Arena.Frontend.parseBytes -/
-- con-ron: ConRon/Arena/Frontend/ExportC.lean:559-569 ConRon.Arena.Frontend.scanErrToError
-- con-ron: ConRon/Arena/Frontend/ExportC.lean:583-612 ConRon.Arena.Frontend.feedChunk
-- con-ron: ConRon/Arena/Frontend/ExportC.lean:571-581 ConRon.Arena.Frontend.applyFinalLine
@[no_expose, l_impl ConRon.Arena.Frontend.parseBytes ConRon.Arena.Frontend.feedChunk
  ConRon.Arena.Frontend.applyFinalLine ConRon.Arena.Frontend.scanErrToError]
def frontRun : FunDecl := lfn () locals (i, ok, nx, ln, f) {
  ok := call front_init();
  ⟪runLoop⟫;
  return 0
}

end L.Front
