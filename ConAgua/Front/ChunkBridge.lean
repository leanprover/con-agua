module

import ConLeche.Verify.Frontend.Chunks
public import ConRon.Arena.Frontend.ExportC
public import ConLeche.Verify.Scan.Proof.Kit

@[expose] public section

/-!
# The last line, read in place or from a copy

The checker's statement runs the twin's streaming parse on one chunk, `parseChunks [b]`; con-ron's
wholesale parse is `parseBytes b`. Both feed every complete line of `b` the same way
(`feedChunk`); they differ in how the last line, one with no newline after it, is read: `parseBytes`
scans it in place (`applyFinalLine st b tail`), the streaming driver scans the carried tail, a copy
of the bytes from the line's start (`chunkFinish`: `applyFinalLine st (b.extract tail b.size) 0`).

con-leche (task #641) proves the line scanner equal to its specification on the line's bytes for
the successes (`scanLineFwd_spec`: the record is the line's), so the two reads of a last line that
scans agree (`scanLineFwd_extract`). For a last line that does not scan, the error tag of the copy's
scan is not determined by con-leche's lemmas; `front_run` claims no verdict there
(docs/deviations.md, D62), so the refinement (`DriverRefine.lean`, `finishFrom`) carries a flag for
the read of the last line and holds for both drivers.
-/

namespace ConAgua.Front.ChunkBridge

open ConRon.Arena ConRon.Arena.Frontend
open ConLeche.Frontend (scanLineFwd scanLineFwd_spec lineRest tailAt nextLine nextLine_ne_zero_iff tailAt_zero
  bytes_extract_tail)

/-- **A last line that scans in place scans the same from a copy of the bytes from its start.** -/
theorem scanLineFwd_extract (b : ByteArray) (t : USize) (hb : b.size < USize.size)
    (r : ConLeche.Frontend.LineRec) (h : scanLineFwd b t = .ok r 0) :
    scanLineFwd (b.extract t.toNat b.size) 0 = .ok r 0 := by
  have ht : tailAt (b.extract t.toNat b.size) 0 = tailAt b t := by
    rw [tailAt_zero, bytes_extract_tail t hb]
  have hl : lineRest (b.extract t.toNat b.size) 0 = lineRest b t := by
    unfold lineRest; rw [ht]
  have hs := scanLineFwd_spec b t
  rw [h] at hs
  have hs' := scanLineFwd_spec (b.extract t.toNat b.size) 0
  cases hc : scanLineFwd (b.extract t.toNat b.size) 0 with
  | err e =>
    rw [hc] at hs'
    simp only at hs'
    rw [hl, hs.1] at hs'
    cases hs'
  | ok r' j' =>
    rw [hc] at hs'
    obtain ⟨h1, h2⟩ := hs'
    rw [hl, hs.1] at h1
    cases h1
    have hz : nextLine (b.extract t.toNat b.size) 0 = 0 := by
      apply Classical.byContradiction
      intro hne
      have := nextLine_ne_zero_iff.mp hne
      rw [hl, ht] at this
      exact nextLine_ne_zero_iff.mpr this hs.2.symm
    rw [h2, hz]

end ConAgua.Front.ChunkBridge
