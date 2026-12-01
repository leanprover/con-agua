module

public import ConAgua.L.Semantics
public import ConAgua.Layout

@[expose] public section

/-!
# The memories the drivers run `check` on after a first run

The L-level side of the drivers that run `check` more than once on the same memory:

* `cmpIn m bs`: `m` with the input replaced by the bytes `bs` (the compared run's second run, on the
  solution's bytes).
* `seqMem0 m out hdrf ctlf hw`: the memory entry 2 of the sequential driver runs on after entry 1
  left `m`: `m`'s word arrays and globals, but `out`, `ctlf` and the byte arrays empty and `hdrf`
  the first `hw` words of `out`. `seqMemW`, `seqMem`: with the globals `plo`, `phi` and the mode
  word set (`seqNext`).

How a backend's machine code makes these memories (the x64 stubs: `ConAgua/Final/CmpStub.lean`,
`ConAgua/Final/SeqLayout.lean`) is the backend's.
-/

namespace ConAgua.Final

open L

/-- The L memory `m` with the input `IN` replaced by the bytes `bs`. -/
def cmpIn (m : Mem) (bs : ByteArray) : Mem :=
  { m with bytes := fun a => if a = IN then bs.data else m.bytes a }

/-- Replacing the input by itself changes nothing. -/
theorem cmpIn_self (m : Mem) : cmpIn m ⟨m.arr8 IN⟩ = m := by
  cases m with
  | mk bytes words glob =>
    simp only [cmpIn, Mem.arr8, Mem.mk.injEq, and_true]
    funext a
    by_cases h : a = IN
    · subst h; simp
    · simp [h]

theorem cmpIn_arr64 (m : Mem) (bs : ByteArray) (s : TieredArray) : (cmpIn m bs).arr64 s = m.arr64 s := rfl
theorem cmpIn_glob (m : Mem) (bs : ByteArray) : (cmpIn m bs).glob = m.glob := rfl
theorem cmpIn_setG (m : Mem) (bs : ByteArray) (g : GVar) (v : Word) :
    (cmpIn m bs).setG g v = cmpIn (m.setG g v) bs := rfl

/-- The sequential driver's entry-2 memory before the globals: `m`'s word arrays and globals, but `out`, `ctlf`
and the byte arrays empty and `hdrf` the first `hw` words of `out`. -/
def seqMem0 (m : Mem) (out hdrf ctlf : ArrId) (hw : Nat) : Mem where
  bytes _ := #[]
  words s := if s = ↑out ∨ s = ↑ctlf then #[] else if s = ↑hdrf then (m.arr64 out).extract 0 hw else m.words s
  glob := m.glob

/-- `M` with `plo := lo`, `phi := hi`, `mode := w` (what the sequential driver sets before each run in place). -/
def seqNext (M : Mem) (mode plo phi : GVar) (w lo hi : Word) : Mem :=
  ((M.setG plo lo).setG phi hi).setG mode w

/-- **The memory a run in place with mode word `w` runs `check` on**: `seqMem0 m` with `plo := lo`, `phi := hi`,
`mode := w`. -/
def seqMemW (m : Mem) (mode plo phi : GVar) (out hdrf ctlf : ArrId) (hw : Nat) (w lo hi : Word) : Mem :=
  seqNext (seqMem0 m out hdrf ctlf hw) mode plo phi w lo hi

/-- **The memory the sequential driver's entry 2 runs `check` on**: `seqMem0 m` with `plo := lo`, `phi := hi`,
`mode := 2`. -/
def seqMem (m : Mem) (mode plo phi : GVar) (out hdrf ctlf : ArrId) (hw : Nat) (lo hi : Word) : Mem :=
  seqMemW m mode plo phi out hdrf ctlf hw 2 lo hi

theorem seqMem0_arr8 (m : Mem) (out hdrf ctlf : ArrId) (hw a : Nat) :
    (seqMem0 m out hdrf ctlf hw).arr8 a = #[] := rfl

theorem seqMem0_arr64 (m : Mem) (out hdrf ctlf : ArrId) (hw : Nat) (s : TieredArray) :
    (seqMem0 m out hdrf ctlf hw).arr64 s =
      if s = ↑out ∨ s = ↑ctlf then #[] else if s = ↑hdrf then (m.arr64 out).extract 0 hw else m.arr64 s := rfl

end ConAgua.Final
