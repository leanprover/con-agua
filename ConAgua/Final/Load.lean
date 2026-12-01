module

public import ConAgua.L.Semantics
public import ConAgua.Layout

@[expose] public section

/-!
# The final theorem's L-level vocabulary

`ACCEPT`, the verdict word for accept, and `loadMem`, the memory the loader sets up from the input
and pin bytes. The machine-level vocabulary (`HarnessCall`, `RegsRestored`) is in
`ConAgua/Final/Statement.lean`.
-/

namespace ConAgua.Final

open L

/-- The verdict word `check` returns first for accept. Not `0`, `1` or `2`, so that a status word
or an unset register is never read as accept. -/
def ACCEPT : Word := 0x4143_4345_5054

/-- The memory the loader sets up: the input bytes in byte array `IN`, the pin data in byte array
`Rom.PB`, and every word array `s` of `sz s` words, all zero (every other byte array empty). -/
def loadMem (b pb : ByteArray) (sz : TieredArray → Nat) : Mem :=
  { bytes := fun a => if a = IN then b.data else if a = Rom.PB then pb.data else #[]
    words := fun s => Array.replicate (sz s) 0 }

end ConAgua.Final
