module

public import ConAgua.Front.StateDR
public import ConAgua.Front.ChunkBridge

@[expose] public section

/-!
# The twin's driver, one line at a time

`finishFrom fin st b i lineNo`: con-ron's parse after `StateD.init`, from position `i`:
`feedChunk`'s lines, then `applyFinalLine` on the tail, read in place (`fin = false`: the wholesale
`parseBytes`, `parseBytes_eq`) or from a copy of the bytes from the tail's start (`fin = true`: the
streaming `parseChunks [b]`, `parseChunks_eq`; `ChunkBridge.lean`). `parseFin fin b` names the two
parses. Its steps: the end of the input (`finishFrom_end`), a last line without a newline
(`finishFrom_last`: the tail `feedChunk` leaves to `applyFinalLine`, which scans and applies it
again, the same record, the same step), and a line with a next one (`finishFrom_next`).
`LineStepI Inv` is one applied line with the relation `Inv` after; `front_run`'s refinement
(`FrontRunRef.lean`) walks these.
-/

open ConLeche ConLeche.Frontend
open ConRon.Arena ConRon.Arena.Frontend
open L.Arena (AM.ok AM.res AM.st AM.run_of_ok)

namespace L.Front


/-- One line, as con-ron applies it after `lineNo` lines, with the relation `Inv` after: the
scanner reads the record `r` at `i` and the next position `q` (the word `nx`), `r` stands where it
may (`lineRecPlaced (lineNo == 0)`), `applyRecord st r` succeeds from `a₀` with the parse state
`st'`, and `Inv m (state after) st'`. -/
def LineStepI (Inv : Mem → AState → StateD → Prop) (b : ByteArray) (i : USize) (lineNo : Nat)
    (nx : Word) (st : StateD) (a₀ : AState) (m : Mem) : Prop :=
  ∃ r q st', scanLineFwd b i = .ok r q ∧ q.toUInt64 = nx ∧ lineRecPlaced (lineNo == 0) r = true ∧
    AM.ok (applyRecord st r) a₀ ∧
    AM.res (applyRecord st r) a₀ = .inl st' ∧ Inv m (AM.st (applyRecord st r) a₀) st'

/-- The twin's two parses of one buffer: the streaming one of one chunk (`true`), the wholesale
one (`false`). -/
def parseFin : Bool → ByteArray → AM (Except (ConRon.Arena.CheckError × Nat) ParseResultD)
  | true, b => parseChunks [b]
  | false, b => parseBytes b

/-- The last line: read in place (`false`), or from a copy of the bytes from its start (`true`). -/
def finalLine (fin : Bool) (st : StateD) (b : ByteArray) (tail : USize) (lineNo : Nat) :
    AM (Except (ConRon.Arena.CheckError × Nat) StateD) :=
  if fin then applyFinalLine st (b.extract tail.toNat b.size) 0 lineNo
  else applyFinalLine st b tail lineNo

/-- The parse after `StateD.init`: the lines from `i`, then the tail. -/
def finishFrom (fin : Bool) (st : StateD) (b : ByteArray) (i : USize) (lineNo : Nat) :
    AM (Except (ConRon.Arena.CheckError × Nat) ParseResultD) := do
  match ← feedChunk st b i lineNo with
  | .error e => pure (.error e)
  | .ok (st, lineNo, tail) =>
    if tail < b.usize then
      match ← finalLine fin st b tail lineNo with
      | .error e => pure (.error e)
      | .ok st => pure (.ok (.ofState st))
    else
      pure (.ok (.ofState st))

theorem parseBytes_eq (b : ByteArray) (h : b.size < USize.size) :
    parseBytes b = (StateD.init >>= fun st => finishFrom false st b 0 0) := by
  unfold parseBytes finishFrom finalLine
  simp only [ge_iff_le, show ¬ USize.size ≤ b.size by omega, ite_false, Bool.false_eq_true]
  rfl

/-- **One chunk is the wholesale parse with the last line read from the carried tail.** -/
theorem parseChunks_eq (b : ByteArray) (hb : b.size < USize.size) :
    parseChunks [b] = (StateD.init >>= fun st => finishFrom true st b 0 0) := by
  funext s
  have hge0 : ¬ 0 + b.size ≥ USize.size := by omega
  simp only [parseChunks, finishFrom, finalLine, parseChunksGo, chunkStep, hge0, ite_false, ite_true,
    ByteArray.isEmpty, ByteArray.size_empty, beq_self_eq_true]
  simp only [bind, StateT.bind, pure, Except.bind]
  cases hI : StateD.init s with
  | error e => rfl
  | ok p =>
    obtain ⟨st, s1⟩ := p
    simp only
    cases hF : feedChunk st b 0 0 s1 with
    | error e => rfl
    | ok q =>
      obtain ⟨r, s2⟩ := q
      cases r with
      | error e => rfl
      | ok t =>
        obtain ⟨st2, lineNo, tail⟩ := t
        simp only [StateT.pure, pure, Except.pure, chunkFinish, ByteArray.isEmpty, ByteArray.size_extract,
          Nat.min_self]
        have hu : b.usize.toNat = b.size := by
          rw [toNat_usize]; exact Nat.mod_eq_of_lt hb
        by_cases ht : tail < b.usize
        · have ht' : tail.toNat < b.size := by
            rw [← hu]; exact USize.lt_iff_toNat_lt.mp ht
          have hne : (b.size - tail.toNat == 0) = false := by
            simp only [beq_eq_false_iff_ne]; omega
          simp only [hne, ht, Bool.false_eq_true, ite_false, ite_true]
          rfl
        · have ht' : b.size ≤ tail.toNat := by
            rw [← hu]; exact Nat.le_of_not_lt (fun h => ht (USize.lt_iff_toNat_lt.mpr h))
          have he : (b.size - tail.toNat == 0) = true := by
            simp only [beq_iff_eq]; omega
          simp only [he, ht, ite_true, ite_false]

theorem parseFin_eq (fin : Bool) (b : ByteArray) (h : b.size < USize.size) :
    parseFin fin b = (StateD.init >>= fun st => finishFrom fin st b 0 0) := by
  cases fin
  · exact parseBytes_eq b h
  · exact parseChunks_eq b h

/-! ## `finishFrom`, one line at a time -/

section steps
variable (fin : Bool) (st : StateD) (b : ByteArray) (i : USize) (lineNo : Nat) (a : AState)

/-- A last line that scans reads the same record from a copy (`ChunkBridge.scanLineFwd_extract`). -/
theorem finalLine_ok (r : LineRec) (hb : b.size < USize.size) (hs : scanLineFwd b i = .ok r 0) :
    finalLine fin st b i lineNo = applyFinalLine st b i lineNo := by
  cases fin
  · rfl
  · simp only [finalLine, ite_true, applyFinalLine, hs,
      ConAgua.Front.ChunkBridge.scanLineFwd_extract b i hb r hs]

theorem finishFrom_end (hi : ¬ i < b.usize) :
    (finishFrom fin st b i lineNo).run a = .ok (.ok (.ofState st), a) := by
  have hi' : ¬ i < USize.ofNat b.size := hi
  unfold finishFrom
  rw [feedChunk, dite_eq_right hi]
  simp [hi']
  rfl

theorem finishFrom_last (r : LineRec) (st' : StateD) (a' : AState) (hi : i < b.usize)
    (hb : b.size < USize.size)
    (hs : scanLineFwd b i = .ok r 0) (hp : lineRecPlaced (lineNo == 0) r = true)
    (hap : (applyRecord st r).run a = .ok (.inl st', a')) :
    (finishFrom fin st b i lineNo).run a = .ok (.ok (.ofState st'), a') := by
  have hi' : i < USize.ofNat b.size := hi
  unfold finishFrom
  rw [feedChunk, dite_eq_left hi]
  simp [hs, hi', finalLine_ok fin st b i lineNo r hb hs, applyFinalLine, applyLine, hp, hap]
  rfl

theorem finishFrom_next (r : LineRec) (q : USize) (st' : StateD) (a' : AState) (hi : i < b.usize)
    (hs : scanLineFwd b i = .ok r q) (hq : q ≠ 0) (hiq : i < q)
    (hp : lineRecPlaced (lineNo == 0) r = true)
    (hap : (applyRecord st r).run a = .ok (.inl st', a')) :
    (finishFrom fin st b i lineNo).run a = (finishFrom fin st' b q (lineNo + 1)).run a' := by
  conv => lhs; unfold finishFrom
  rw [feedChunk, dite_eq_left hi]
  simp [hs, hq, StateT.run_bind, applyLine, hp, hap, hiq]
  rfl

end steps

end L.Front
