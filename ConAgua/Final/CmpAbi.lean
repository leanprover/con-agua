module

public import ConAgua.Final.CmpStub
public import ConAgua.Final.CmpRuns
public import ConAgua.Final.SeqLayout
import Kraken.X64.Registers

@[expose] public section

/-!
# The compared run's driver `ca_compare`: the calls and what a run means (lane compare)

The compared run's entries (`ca_start_ac` threaded, `ca_start_c` sequential): how the harness
calls them (`AbiCall` with a solution; the machine proofs' form `CmpCall`, `Checker/CmpCall.lean`), the L runs they make (the front `CmpFront45`, then mode `7` or `6` and the
jobs; `ConAgua/Final/CmpRuns.lean`), and what a return with the jobs' count means (`CmpHiT`). What an
accepting or failing run means (`CmpAccT`, `CmpErrT`, `CmpAccS`, `CmpErrS`) is L-level
(`ConAgua/Final/CmpRuns.lean`), at the sizes `abiSz tab`.
-/

namespace ConAgua.Final

open L L.Compiler L.Arena

/-- **A return of `ca_start_ac` with `rdx = 0`, `rax ≥ 2^63`** (the jobs' count `kS + kC` in `rax`,
the memory `d`): the front, mode `7` returning `2^63 + kC`, `rax = 2^63 + kS + kC`, and the region at
`base` holds mode `7`'s final memory in the stub's layout (the solution's bytes at `sa` as the
input, the pin data at `pins`). -/
def CmpHiT (tab : Tab) (p : Prog) (mode : GVar) (bC bS pb : ByteArray) (base sa pins : Nat) (rax : Word)
    (d : DataMem) : Prop :=
  ∃ rs5 m5 rs7 m7, CmpFront45 (abiSz tab) p mode bC bS pb rs5 m5 ∧ cmpRun p (m5.setG mode 7) = .ok (rs7, m7) ∧
    2 ^ 63 ≤ (rs7.getD 0 0).toNat ∧
    rax = 9223372036854775808 + ((rs5.getD 0 0 - 9223372036854775808) + (rs7.getD 0 0 - 9223372036854775808)) ∧
    MemRel (abiLayout tab base sa bS.size pins pb.size) m7 d

end ConAgua.Final
