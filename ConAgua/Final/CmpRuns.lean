module

public import ConAgua.Final.SeqMem
public import ConAgua.Final.Load
public import ConAgua.L.Tab

@[expose] public section

/-!
# The compared run at the L level: the runs of `check` and what an outcome means

The compared run (`--compare`: a challenge's and a solution's export files) runs `check` several
times. Its front: mode `4` on the loaded memory of the challenge's bytes (`cmpM4`), then mode `5` on
that run's final memory with the input replaced by the solution's bytes (`cmpM5`). Then either one
run with mode `7` (the threaded variant: `CmpAccT`, `CmpErrT`) or mode `6` followed by two runs in
place, mode `8` (the solution's jobs) and `9` (the challenge's jobs) (the sequential variant:
`CmpAccS`, `CmpErrS`).

All of this is stated for any sizes `sz` of the word arrays the loader allocates (`loadMem`), so
that a backend with its own memory layout can use it; the x64 backend's are `abiSz checkerTab`.
That the sequential variant's accept is the twin's (`TwinComparesAccepts`) is `cmpAccS_twin`
(`ConAgua/Final/CmpSeqTwin.lean`).
-/

namespace ConAgua.Final

open L

/-- A run of `check` with the final theorems' fuel. -/
abbrev cmpRun (p : Prog) (m : Mem) : Except Err (List Word × Mem) := L.run p abiFuel "check" [] m

/-- Mode `4`'s memory: the loaded memory of the challenge's bytes with the mode word `4`. -/
def cmpM4 (sz : TieredArray → Nat) (mode : GVar) (bC pb : ByteArray) : Mem := (loadMem bC pb sz).setG mode 4

/-- Mode `5`'s memory: mode `4`'s final memory with the input replaced by the solution's bytes and
the mode word `5`. -/
def cmpM5 (mode : GVar) (m4 : Mem) (bS : ByteArray) : Mem := (cmpIn m4 bS).setG mode 5

/-- The frozen buffer mode `5` leaves: the first `OUT[1]` words of `out`. -/
def cmpBuf (out : ArrId) (m : Mem) : Array Word := (m.arr64 out).extract 0 ((m.arr64 out).getD 1 0).toNat

/-! ## The compared run of lane compare2: `ca_start_ac`, `ca_start_c`

Both run modes `4` and `5` (the front, `CmpFront45`), then on mode `5`'s final memory with the
mode word `7` (threaded: one frozen buffer with two headers) or `6` (sequential: the header only),
the sequential run then entry 2 in place with the mode word `8` (the solution's jobs `[0, kS)`)
and, on the memory that run left, `9` (the challenge's jobs `[0, kC)`). -/

/-- **The front**: modes `4` and `5` (the solution's bytes) ran, each returning `2^63` or more, mode
`5` ending in `m5` with the result `rs5` (`2^63 + kS`). -/
def CmpFront45 (sz : TieredArray → Nat) (p : Prog) (mode : GVar) (bC bS pb : ByteArray) (rs5 : List Word) (m5 : Mem) :
    Prop :=
  bC.size < 2 ^ 63 ∧ pb.size < 2 ^ 63 ∧ bS.size < 2 ^ 63 ∧
  ∃ rs4 m4, cmpRun p (cmpM4 sz mode bC pb) = .ok (rs4, m4) ∧ 2 ^ 63 ≤ (rs4.getD 0 0).toNat ∧
    cmpRun p (cmpM5 mode m4 bS) = .ok (rs5, m5) ∧ 2 ^ 63 ≤ (rs5.getD 0 0).toNat

/-- **The front stops with an accept**: mode `4` returns `ACCEPT`, or it returns `2^63` or more and
mode `5` returns `ACCEPT`. -/
def CmpFrontAcc45 (sz : TieredArray → Nat) (p : Prog) (mode : GVar) (bC bS pb : ByteArray) : Prop :=
  bC.size < 2 ^ 63 ∧ pb.size < 2 ^ 63 ∧ ∃ rs4 m4, cmpRun p (cmpM4 sz mode bC pb) = .ok (rs4, m4) ∧
    (rs4.getD 0 0 = ACCEPT ∨ (2 ^ 63 ≤ (rs4.getD 0 0).toNat ∧ bS.size < 2 ^ 63 ∧
      ∃ rs5 m5, cmpRun p (cmpM5 mode m4 bS) = .ok (rs5, m5) ∧ rs5.getD 0 0 = ACCEPT))

/-- **The front fails**: mode `4`'s run, or (mode `4` returning `2^63` or more) mode `5`'s, fails
with an error of code `k`. -/
def CmpFrontErr45 (sz : TieredArray → Nat) (p : Prog) (mode : GVar) (bC bS pb : ByteArray) (k : Word) : Prop :=
  bC.size < 2 ^ 63 ∧ pb.size < 2 ^ 63 ∧
  ((∃ e, cmpRun p (cmpM4 sz mode bC pb) = .error e ∧ e.code = k) ∨
   ∃ rs4 m4, cmpRun p (cmpM4 sz mode bC pb) = .ok (rs4, m4) ∧ 2 ^ 63 ≤ (rs4.getD 0 0).toNat ∧
    bS.size < 2 ^ 63 ∧ ∃ e, cmpRun p (cmpM5 mode m4 bS) = .error e ∧ e.code = k)

/-- **An accepting return of `ca_start_ac`** (`rdx = 0`, `rax = ACCEPT`): the front stopped with an
accept, or mode `7` returned `ACCEPT`. -/
def CmpAccT (sz : TieredArray → Nat) (p : Prog) (mode : GVar) (bC bS pb : ByteArray) : Prop :=
  CmpFrontAcc45 sz p mode bC bS pb ∨ ∃ rs5 m5, CmpFront45 sz p mode bC bS pb rs5 m5 ∧
    ∃ rs7 m7, cmpRun p (m5.setG mode 7) = .ok (rs7, m7) ∧ rs7.getD 0 0 = ACCEPT

/-- **A failing return of `ca_start_ac`** (`rdx = 2`): the front, or mode `7`, failed with an error
of code `k`. -/
def CmpErrT (sz : TieredArray → Nat) (p : Prog) (mode : GVar) (bC bS pb : ByteArray) (k : Word) : Prop :=
  CmpFrontErr45 sz p mode bC bS pb k ∨ ∃ rs5 m5, CmpFront45 sz p mode bC bS pb rs5 m5 ∧
    ∃ e, cmpRun p (m5.setG mode 7) = .error e ∧ e.code = k

/-- **An accepting return of `ca_start_c`** (`rdx = 0`, `rax = ACCEPT`): the front stopped with an
accept; or mode `6` returned `ACCEPT`; or it returned `2^63 + kC`, entry 2 in place with the mode
word `8` over `[0, kS)` returned `ACCEPT`, and on the memory that run left, with the mode word
`9` over `[0, kC)`, too. -/
def CmpAccS (sz : TieredArray → Nat) (p : Prog) (mode plo phi : GVar) (out hdrf ctlf : ArrId) (hw : Nat)
    (bC bS pb : ByteArray) : Prop :=
  CmpFrontAcc45 sz p mode bC bS pb ∨ ∃ rs5 m5, CmpFront45 sz p mode bC bS pb rs5 m5 ∧
    ∃ rs6 m6, cmpRun p (m5.setG mode 6) = .ok (rs6, m6) ∧
    (rs6.getD 0 0 = ACCEPT ∨ (2 ^ 63 ≤ (rs6.getD 0 0).toNat ∧
      ∃ rs8 m8, cmpRun p (seqMemW m6 mode plo phi out hdrf ctlf hw 8 0 (rs5.getD 0 0 - 9223372036854775808)) =
        .ok (rs8, m8) ∧ rs8.getD 0 0 = ACCEPT ∧
      ∃ rs9 m9, cmpRun p (seqNext m8 mode plo phi 9 0 (rs6.getD 0 0 - 9223372036854775808)) = .ok (rs9, m9) ∧
        rs9.getD 0 0 = ACCEPT))

/-- **A failing return of `ca_start_c`** (`rdx = 2`): the front, mode `6`, the solution's jobs or
(those accepting) the challenge's jobs failed with an error of code `k`. -/
def CmpErrS (sz : TieredArray → Nat) (p : Prog) (mode plo phi : GVar) (out hdrf ctlf : ArrId) (hw : Nat)
    (bC bS pb : ByteArray) (k : Word) : Prop :=
  CmpFrontErr45 sz p mode bC bS pb k ∨ ∃ rs5 m5, CmpFront45 sz p mode bC bS pb rs5 m5 ∧
    ((∃ e, cmpRun p (m5.setG mode 6) = .error e ∧ e.code = k) ∨
     ∃ rs6 m6, cmpRun p (m5.setG mode 6) = .ok (rs6, m6) ∧ 2 ^ 63 ≤ (rs6.getD 0 0).toNat ∧
      ((∃ e, cmpRun p (seqMemW m6 mode plo phi out hdrf ctlf hw 8 0 (rs5.getD 0 0 - 9223372036854775808)) =
          .error e ∧ e.code = k) ∨
       ∃ rs8 m8, cmpRun p (seqMemW m6 mode plo phi out hdrf ctlf hw 8 0 (rs5.getD 0 0 - 9223372036854775808)) =
          .ok (rs8, m8) ∧ rs8.getD 0 0 = ACCEPT ∧
        ∃ e, cmpRun p (seqNext m8 mode plo phi 9 0 (rs6.getD 0 0 - 9223372036854775808)) = .error e ∧ e.code = k))

end ConAgua.Final
