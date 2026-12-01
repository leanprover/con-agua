module

public import ConAgua.L.Semantics

@[expose] public section

/-!
# The array stores as functions of the state

`st8_run`, `st64_run`, `st32_run`: one store of L's semantics (`L.st8` …) run on a state is the
bounds check and, in bounds, the state with the array updated.
-/

namespace L

theorem st8_run (a : ArrId) (j w : Word) (s : St) : (L.st8 a j w).run s =
    if j.toNat < (s.mem.arr8 a).size then .ok ((), { s with mem := s.mem.set8 a j w }) else .error .oob := by
  show (if j.toNat < (s.mem.arr8 a).size then (set { s with mem := s.mem.set8 a j w } : M Unit) else throw .oob).run s = _
  split <;> rfl

theorem st64_run (a : TieredArray) (j w : Word) (s : St) : (L.st64 a j w).run s =
    if j.toNat < (s.mem.arr64 a).size then .ok ((), { s with mem := s.mem.set64 a j w }) else .error .oob := by
  show (if j.toNat < (s.mem.arr64 a).size then (set { s with mem := s.mem.set64 a j w } : M Unit) else throw .oob).run s = _
  split <;> rfl

theorem st32_run (a : TieredArray) (j w : Word) (s : St) : (L.st32 a j w).run s =
    if (j / 2).toNat < (s.mem.arr64 a).size then .ok ((), { s with mem := s.mem.set32 a j w }) else .error .oob := by
  show (if (j / 2).toNat < (s.mem.arr64 a).size then (set { s with mem := s.mem.set32 a j w } : M Unit) else throw .oob).run s = _
  split <;> rfl

end L
