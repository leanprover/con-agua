module

import ConAgua.L.VcSubst
public import ConAgua.Arena.MemoLibRel
public import ConLeche.Frontend.Scan.Records
public import ConLeche.Frontend.IdTable
public import ConAgua.L.ErrSpec
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import Std.WP.Tactic
import Std.WP.Triple.SpecLemmas

@[expose] public section

/-!
# The parse state's id tables: a dense array plus a sparse overflow (`IdTable`)

con-ron's `StateD` (`proof/ConRon/Arena/Frontend/ExportC.lean:99`) keeps its name, level
and expression tables as con-leche's `IdTable` (`ConLeche/Frontend/Scan/Types.lean:330`): a dense
`Array` that grows by `push` at its frontier, and a sparse `Std.HashMap Nat` for a gap or an
out-of-order id. Here, for table `b` (`NID` 64, `LID` 65, `EID` 66):

* the dense part is word array `b` (its capacity fixed by the harness) with its size in
  `CTL[szC b]` (`70`, `71`, `72`); entry `i < size` is the handle word, stored at 32 bits: the
  half `i & 1` of word `i >> 1` (bits `32 * (i & 1)` … `+ 31`; con-ron's handles are `u32`), so
  the capacity in entries is twice the array's length; a write is a read-modify-write of the word;
* the sparse part is a memo-library table (`MemoLib.lean`, open addressing, one-word keys) at array
  `spArr b` (`NIDS`, `LIDS`, `EIDS`), stamp and count `CTL[2b - 64]`, `CTL[2b - 63]` (`64‥69`).

The L functions, generic in the table (the memo's `find`/`put` named by the instance):
* `tbl_get(i)` (`StateD.name`/`level`/`expr`, through `IdTable.get?`): the dense entry below the
  size, else the sparse probe's value; abort with the reject `rj` if unbound (`rj = 0`, class
  `0`, for a read the twin does not make at that point).
* `tbl_fresh(i)` (`StateD.freshName`/…, through `IdTable.bound`): abort with the reject `rj` if
  bound.
* `tbl_put(i, h)` (`IdTable.insert`): at the frontier (and below the capacity) a push, below it an
  overwrite, else the sparse map.

Two differences from the twin, both outside its reachable behaviour: an id word `TOMB = NONE =
2^64 - 1` (what `read_nat` returns past 18 digits) is refused on the sparse path, and the dense
array stops growing at its capacity, where the twin's `push` would reallocate (the ids go to the
sparse map then, which accepts them up to its own load limit). `IdTable.bound`'s shortcut
(`sparse.isEmpty` skips the hash) is not mirrored: the memo keeps a count, but nothing relates it
to the map's emptiness; `tbl_fresh` probes (one slot when the map is empty). Listed in
`docs/deviations.md`.

Each spec's post is an equation about a named model (`tblOK`, `tblW`, `tblFresh`, `tblPutW`); the
unified models of the reads and tests, both outcomes, are `tblGetE` and `tblFreshE` (a reject is
an unbound, resp. bound, id: `tblGetE_rej`, `tblFreshE_rej`). The relation `TblR` and its
lemmas are in `StateDR.lean`.
-/

set_option experimental.vcgen true

open Std.WP
open scoped Lean.Order
open L.Arena
open ConRon.Arena

namespace L.Front

/-- The `CTL` word holding table `b`'s dense size. -/
def szC (b : ArrId) : Word := UInt64.ofNat (b + 6)

/-- Table `b`'s sparse overflow array: `NIDS`, `LIDS`, `EIDS` for `NID`, `LID`, `EID`. -/
def spArr (b : ArrId) : ArrId := if b = NID then NIDS else if b = LID then LIDS else EIDS

/-- Table `b`'s sparse overflow: array `spArr b`, stamp `CTL[2b - 64]`, count `CTL[2b - 63]`. -/
def spS (b : ArrId) : MemoSch := ⟨spArr b, UInt64.ofNat (2 * b - 64)⟩

/-! ## Models -/

/-- The dense size of table `b`. -/
def szW (m : Mem) (b : ArrId) : Word := rdW (m.arr64 CTL) (szC b)

/-- The sparse probe of table `b` for id `i`. -/
def spF (m : Mem) (b : ArrId) (i : Word) : List Word := mfindG (spS b) m i 0

/-- The bit offset of dense entry `i`'s half in its word. -/
def dSh (i : Word) : Word := (i &&& 1) <<< 5

/-- Dense entry `i` of word array `a`: the 32-bit half `i & 1` of word `i >> 1`. -/
def dnW (a : Array Word) (i : Word) : Word := (rdW a (i >>> 1) >>> dSh i) &&& (0xFFFFFFFF : Word)

/-- Word `w` with the half of entry `i` replaced by the low 32 bits of `h`. -/
def dnSet (w i h : Word) : Word :=
  (w &&& ((0xFFFFFFFF00000000 : Word) >>> dSh i)) ||| ((h &&& 0xFFFFFFFF) <<< dSh i)

/-- Id `i` of table `b` is bound (the L code returns rather than aborts). -/
def tblOK (m : Mem) (b : ArrId) (i : Word) : Bool :=
  if i < szW m b then decide ((i >>> 1).toNat < (m.arr64 b).size)
  else i != TOMB && decide (spF m b i ≠ []) && (spF m b i).headD 0 != 0

/-- The handle word id `i` of table `b` holds. -/
def tblW (m : Mem) (b : ArrId) (i : Word) : Word :=
  if i < szW m b then dnW (m.arr64 b) i else mvG (spS b) m ((spF m b i).tail.headD 0)

/-- Id `i` of table `b` is unbound (and not `TOMB`). -/
def tblFresh (m : Mem) (b : ArrId) (i : Word) : Bool :=
  !decide (i < szW m b) && i != TOMB && decide (spF m b i ≠ []) && (spF m b i).headD 0 == 0

/-- Id `i` of table `b` is bound: below the dense size, or a hit of the sparse probe (`tbl_fresh`
aborts with its reject). -/
def tblBound (m : Mem) (b : ArrId) (i : Word) : Bool :=
  decide (i < szW m b) || (i != TOMB && decide (spF m b i ≠ []) && (spF m b i).headD 0 != 0)

/-- **`tbl_get`'s unified model**, both outcomes: the handle word of a bound id, the abort `rj` on
an unbound one (`tblFresh`), class `0` (`.oob`) where the L code aborts otherwise (`TOMB`, a dense
read out of bounds). -/
def tblGetE (m : Mem) (b : ArrId) (rj : Word) (i : Word) : Except Err Word :=
  if tblOK m b i = true then .ok (tblW m b i)
  else if tblFresh m b i = true then .error (.abort rj)
  else .error .oob

/-- **`tbl_fresh`'s unified model**, both outcomes: `0` for an unbound id, the abort `rj` on a bound
one (`tblBound`), class `0` (`.oob`) otherwise (`TOMB`). -/
def tblFreshE (m : Mem) (b : ArrId) (rj : Word) (i : Word) : Except Err Word :=
  if tblFresh m b i = true then .ok 0
  else if tblBound m b i = true then .error (.abort rj)
  else .error .oob

/-- The memory after binding id `i` of table `b` to handle word `h` (`IdTable.insert`), `none`
where the L code aborts. -/
def tblPutW (m : Mem) (b : ArrId) (i h : Word) : Option Mem :=
  if i = szW m b ∧ i >>> 1 < m.len64 b then
    some ((m.set64 b (i >>> 1) (dnSet (rdW (m.arr64 b) (i >>> 1)) i h)).set64 CTL (szC b) (i + 1))
  else if i < szW m b then
    (if (i >>> 1).toNat < (m.arr64 b).size then
      some (m.set64 b (i >>> 1) (dnSet (rdW (m.arr64 b) (i >>> 1)) i h)) else none)
  else if i = TOMB then none
  else msetG (spS b) m i 0 h

/-- After an interning returned `(h, m')`: bind id `i` of table `b` to `h` (`h` must be a 32-bit
handle). -/
def putK (b : ArrId) (i : Word) : Option (Word × Mem) → Option Mem
  | some (h, m') => if h < 0x100000000 then tblPutW m' b i h else none
  | none => none

@[arena_grind =] theorem putK_some (b : ArrId) (i h : Word) (m' : Mem) :
    putK b i (some (h, m')) = if h < 0x100000000 then tblPutW m' b i h else none :=
  rfl

/-! ## The L functions -/

/-- `tbl_get(i)` of table `b`, the sparse probe `fnd`; an unbound id aborts with `rj` (the
twin's reject `undefined … index`, or `0` where L reads a table the twin does not read at that
point).
con-leche: ConLeche/Frontend/IdTable.lean:39-41 ConLeche.Frontend.IdTable.get? -/
@[no_expose] def tblGetG (b : ArrId) (fnd : FnName) (rj : Word) : FunDecl :=
  let _sa : ArrId := spArr b
  lfn (i) locals (fd, j, d) {
    if i < CTL.u64[⟪szC b⟫] { return b⟨0⟩.u32[i] };
    if i == ⟪TOMB⟫ { abort };
    ⟪.call [1, 2, 3] fnd [.var 0, .const 0]⟫;
    if fd == 0 { abort rj };
    return _sa.u64[j * 4 + 3]
  }

/-- `tbl_fresh(i)` of table `b`, the sparse probe `fnd`; a bound id aborts with `rj` (the twin's
reject `… index … is already bound`).
con-leche: ConLeche/Frontend/IdTable.lean:56-65 ConLeche.Frontend.IdTable.bound -/
@[no_expose] def tblFreshG (b : ArrId) (fnd : FnName) (rj : Word) : FunDecl := lfn (i) locals (fd, j, d) {
  if i < CTL.u64[⟪szC b⟫] { abort rj };
  if i == ⟪TOMB⟫ { abort };
  ⟪.call [1, 2, 3] fnd [.var 0, .const 0]⟫;
  if fd != 0 { abort rj };
  return 0
}

/-- `tbl_put(i, h)` of table `b`, the sparse probe `fnd` and put `pt`.
con-leche: ConLeche/Frontend/IdTable.lean:43-50 ConLeche.Frontend.IdTable.insert -/
@[no_expose] def tblPutG (b : ArrId) (fnd pt : FnName) : FunDecl := lfn (i, h) locals (s, fd, j, d, z) {
  s := CTL.u64[⟪szC b⟫];
  if i == s && i >> 1 < len(b.u64) {
    b⟨0⟩.u32[i] := h;
    CTL.u64[⟪szC b⟫] := i + 1;
    return 0
  };
  if i < s {
    b⟨0⟩.u32[i] := h;
    return 0
  };
  if i == ⟪TOMB⟫ { abort };
  ⟪.call [3, 4, 5] fnd [.var 0, .const 0]⟫;
  ⟪.call [6] pt [.var 0, .const 0, .var 1, .var 3, .var 4]⟫;
  return 0
}

/-! ## The specs -/


/-! ## The relation: table `b` represents an `IdTable` -/

/-- The three tables. -/
def TblIx (b : ArrId) : Prop := b = 64 ∨ b = 65 ∨ b = 66

/-- The tables' arrays: dense `64‥66`, sparse `72‥74`. -/
def idArrs : List TieredArray := [NID, LID, EID, NIDS, LIDS, EIDS]

/-- The tables' `CTL` words: sparse stamps and counts `64‥69`, dense sizes `70‥72`. -/
def idCtl : List Word := [64, 65, 66, 67, 68, 69, 70, 71, 72]

/-- The sparse maps' keys: the id word, second word `0`. -/
def idKey : MemoKey Nat where
  dk k1 _ := k1.toNat
  ek x := (x.toUInt64, 0)
  ok k1 k2 := k1 ≠ TOMB ∧ k2 = 0
  ek_dk k1 k2 h := by simp [h.2]
  ok_tomb _ _ h := h.1

/-- A sparse value word denotes a handle: the word is below `2^32`. -/
def hVR {k : IdxKind} (_ : Mem) (w : Word) (v : Idx k) : Prop := v = decI w ∧ HW w

theorem hVR_stable {k : IdxKind} (S : MemoSch) : VStable S (hVR (k := k)) := fun _ _ _ _ _ h => h

/-- **Table `b` of `m` represents `t`** at every word id: below the dense size the dense entry
(a 32-bit half word, `dnW`), at or above it the sparse map `sp` (`MemoRV`), which the twin's `get?`
reaches through its own dense-then-sparse order. -/
structure TblR {k : IdxKind} (m : Mem) (b : ArrId) (t : ConLeche.Frontend.IdTable (Idx k)) :
    Prop where
  size : (m.arr64 b).size < 2 ^ 63
  ctl : (szC b).toNat < (m.arr64 CTL).size
  sz : (szW m b).toNat ≤ 2 * (m.arr64 b).size
  dense : ∀ i : Word, i < szW m b →
    t.get? i.toNat = some (decI (dnW (m.arr64 b) i)) ∧ HW (dnW (m.arr64 b) i)
  sparse : ∃ sp : Std.HashMap Nat (Idx k), MemoRV (spS b) idKey hVR m sp ∧
    ∀ i : Word, ¬ i < szW m b → t.get? i.toNat = sp[i.toNat]?

section tbl
variable {k : IdxKind}

theorem toNat_ofNat_size (n : Nat) (h : n < 2 ^ 63) : (UInt64.ofNat n).toNat = n := by
  rw [UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)]

theorem spS_wf (b : ArrId) (hb : TblIx b) : (spS b).WF := by
  rcases hb with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem tomb_toNat : TOMB.toNat = 2 ^ 64 - 1 := rfl

/-! ### Dense entries at 32 bits -/

theorem dnW_lt (a : Array Word) (i : Word) : (dnW a i).toNat < 2 ^ 32 := by
  unfold dnW
  rw [UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

/-! The bits of the two masks and of a two-halves word (no `bv_decide`: its native axioms would
reach the final theorems). -/

theorem lo32_getLsbD (k : Nat) : (4294967295#64).getLsbD k = decide (k < 32) := by
  rw [BitVec.getLsbD_ofNat]
  have : (4294967295 : Nat) = 2^32-1 := rfl
  rw [this, Nat.testBit_two_pow_sub_one]; by_cases k < 32 <;> simp_all <;> omega

theorem hi32_getLsbD (k : Nat) :
    (18446744069414584320#64).getLsbD k = decide (32 ≤ k ∧ k < 64) := by
  have : (18446744069414584320#64) = ~~~(4294967295#64) := by decide
  rw [this, BitVec.getLsbD_not, lo32_getLsbD]
  by_cases k < 32 <;> by_cases k < 64 <;> simp_all <;> omega

theorem lo32_getElem (k : Nat) (hk : k < 64) : (4294967295#64)[k] = decide (k < 32) := by
  rw [← BitVec.getLsbD_eq_getElem, lo32_getLsbD]

theorem hi32_getElem (k : Nat) (hk : k < 64) : (18446744069414584320#64)[k] = decide (32 ≤ k) := by
  rw [← BitVec.getLsbD_eq_getElem, hi32_getLsbD]; simp [hk]

/-- A 32-bit `h` written to the half at bit `si` of `w`, read back from the half at bit `sj`. -/
theorem half_core (w h : Word) (hh : h < 0x100000000) (si sj : Word) (hi : si = 0 ∨ si = 32)
    (hj : sj = 0 ∨ sj = 32) :
    (((w &&& ((0xFFFFFFFF00000000 : Word) >>> si)) ||| (h <<< si)) >>> sj) &&& (0xFFFFFFFF : Word)
    = if sj = si then h else (w >>> sj) &&& (0xFFFFFFFF : Word) := by
  have hn : (32 : Word) ≠ 0 := by decide
  have hb : ∀ k, 32 ≤ k → h.toBitVec.getLsbD k = false := fun k h32 => by
    rw [BitVec.getLsbD, UInt64.toNat_toBitVec]
    apply Nat.testBit_lt_two_pow
    have : h.toNat < 2^32 := UInt64.lt_iff_toNat_lt.mp hh
    exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) h32)
  have hbe : ∀ k (hk : k < 64), 32 ≤ k → h.toBitVec[k] = false := fun k hk h32 => by
    rw [← BitVec.getLsbD_eq_getElem, hb k h32]
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
    simp only [hn, hn.symm, ite_true, ite_false] <;>
    apply UInt64.toBitVec_inj.mp <;> simp <;> ext k hk <;> simp only [← BitVec.getLsbD_eq_getElem]
  all_goals (try simp [lo32_getLsbD, hi32_getLsbD, hk])
  all_goals
    by_cases h32 : k < 32
    · have a1 : ¬ 32 ≤ k := by omega
      have a2 : 32 + k < 64 := by omega
      have a3 : ¬ 32 + k < 32 := by omega
      have a4 := hbe (32 + k) a2 (by omega)
      simp [h32, a1, a2, a3, a4, lo32_getElem, hi32_getElem]
    · have a1 : 32 ≤ k := by omega
      have a2 := hbe k hk a1
      simp [h32, a1, a2, lo32_getElem, hi32_getElem]

theorem and1_toNat (i : Word) : (i &&& 1).toNat = i.toNat % 2 := by
  rw [UInt64.toNat_and]; simp [Nat.and_one_is_mod]

theorem dSh_eq (i : Word) : dSh i = if i.toNat % 2 = 0 then 0 else 32 := by
  unfold dSh
  rcases Nat.mod_two_eq_zero_or_one i.toNat with h | h
  · have : i &&& 1 = 0 := UInt64.toNat_inj.mp (by rw [and1_toNat, h]; rfl)
    rw [this, ite_eq_left h]; decide
  · have : i &&& 1 = 1 := UInt64.toNat_inj.mp (by rw [and1_toNat, h]; rfl)
    rw [this, ite_eq_right (by omega)]; decide

theorem shr1_toNat (i : Word) : (i >>> 1).toNat = i.toNat / 2 := by
  rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]

theorem dSh_cases (i : Word) : dSh i = 0 ∨ dSh i = 32 := by
  rw [dSh_eq]; split <;> simp

theorem eq_iff_dSh (i j : Word) (hj : j >>> 1 = i >>> 1) : dSh j = dSh i ↔ j = i := by
  have h1 := congrArg UInt64.toNat hj
  rw [shr1_toNat, shr1_toNat] at h1
  constructor
  · intro h
    rw [dSh_eq, dSh_eq] at h
    apply UInt64.toNat_inj.mp
    split at h <;> split at h <;> first | omega | (exfalso; revert h; decide)
  · intro h; rw [h]

/-- The half-word update: entry `j` of the word `i >> 1` after writing `h` to entry `i`. -/
theorem dnSet_get (w i j h : Word) (hh : h < 0x100000000) (hj : j >>> 1 = i >>> 1) :
    (dnSet w i h >>> dSh j) &&& (0xFFFFFFFF : Word) =
      if j = i then h else (w >>> dSh j) &&& (0xFFFFFFFF : Word) := by
  unfold dnSet
  have hm : h &&& (0xFFFFFFFF : Word) = h := by
    apply UInt64.toNat_inj.mp
    rw [mask32_toNat]
    exact Nat.mod_eq_of_lt (UInt64.lt_iff_toNat_lt.mp hh)
  rw [hm, half_core w h hh _ _ (dSh_cases i) (dSh_cases j)]
  simp only [eq_iff_dSh i j hj]

/-- Distinct entries in distinct words, or distinct halves. -/
theorem dnW_set (a : Array Word) (i j h : Word) (hh : h.toNat < 2 ^ 32) :
    dnW (a.set! (i >>> 1).toNat (dnSet (rdW a (i >>> 1)) i h)) j =
      if j = i ∧ (i >>> 1).toNat < a.size then h else dnW a j := by
  have hh' : h < 0x100000000 := UInt64.lt_iff_toNat_lt.mpr (by simpa using hh)
  unfold dnW
  rw [rdW_set!]
  by_cases hj : j >>> 1 = i >>> 1
  · by_cases hi : (i >>> 1).toNat < a.size
    · rw [ite_eq_left ⟨by rw [hj], hi⟩, dnSet_get _ _ _ _ hh' hj]
      by_cases e : j = i
      · rw [ite_eq_left e, ite_eq_left ⟨e, hi⟩]
      · rw [ite_eq_right e, ite_eq_right (fun c => e c.1), hj]
    · rw [ite_eq_right (fun c => hi c.2), ite_eq_right (fun c => hi c.2)]
  · have hne : j ≠ i := fun e => hj (by rw [e])
    have : (i >>> 1).toNat ≠ (j >>> 1).toNat := fun e => hj (UInt64.toNat_inj.mp e).symm
    rw [ite_eq_right (fun c => this c.1), ite_eq_right (fun c => hne c.1)]

/-- An id below a dense size that fits in `2^63` is not `TOMB`. -/
theorem ne_tomb_of_lt {i s : Word} (h : i < s) : i ≠ TOMB := by
  intro e; subst e; have := UInt64.lt_iff_toNat_lt.mp h; have := s.toNat_lt; rw [tomb_toNat] at *
  omega

theorem TblR.read (m : Mem) (b : ArrId) (t : ConLeche.Frontend.IdTable (Idx k)) (h : TblR m b t)
    (i : Word) (hok : tblOK m b i = true) :
    t.get? i.toNat = some (decI (tblW m b i)) ∧ HW (tblW m b i) := by
  unfold tblOK at hok
  unfold tblW
  by_cases hs : i < szW m b
  · simp only [hs, ↓reduceIte]; exact h.dense i hs
  · simp only [hs, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok ⊢
    obtain ⟨⟨ht, hr⟩, hh⟩ := hok
    obtain ⟨sp, hR, hg⟩ := h.sparse
    obtain ⟨v, hv, hv1, hv2⟩ := memoRV_hit (spS b) idKey hVR m sp hR i 0 hr hh ⟨ht, rfl⟩
    rw [hg i hs]
    simp only [idKey] at hv
    rw [hv, hv1]
    exact ⟨rfl, hv2⟩

theorem TblR.fresh (m : Mem) (b : ArrId) (t : ConLeche.Frontend.IdTable (Idx k)) (h : TblR m b t)
    (i : Word) (hf : tblFresh m b i = true) : t.get? i.toNat = none := by
  unfold tblFresh at hf
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, bne_iff_ne, ne_eq,
    decide_eq_true_eq, beq_iff_eq] at hf
  obtain ⟨⟨⟨hs, ht⟩, hr⟩, hh⟩ := hf
  obtain ⟨sp, hR, hg⟩ := h.sparse
  rw [hg i hs]
  exact memoRV_miss (spS b) idKey hVR m sp hR i 0 ⟨ht, rfl⟩ hr hh

/-- A bound id is not `NONE` (`TOMB`). -/
theorem tblOK_ne_tomb {m : Mem} {b : ArrId} (i : Word) (hok : tblOK m b i = true) : i ≠ TOMB := by
  unfold tblOK at hok
  by_cases hs : i < szW m b
  · exact ne_tomb_of_lt hs
  · simp only [hs, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at hok; exact hok.1.1

/-- An unbound id is not `NONE` (`TOMB`). -/
theorem tblFresh_ne_tomb {m : Mem} {b : ArrId} (i : Word) (hf : tblFresh m b i = true) :
    i ≠ TOMB := by
  unfold tblFresh at hf
  simp only [Bool.and_eq_true, bne_iff_ne] at hf; exact hf.1.1.2

/-! ### The unified models' outcomes -/

theorem tblGetE_ok {m : Mem} {b : ArrId} {rj i w : Word} (h : tblGetE m b rj i = .ok w) :
    tblOK m b i = true ∧ w = tblW m b i := by
  unfold tblGetE at h; split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · split at h <;> cases h

theorem tblFreshE_ok {m : Mem} {b : ArrId} {rj i w : Word} (h : tblFreshE m b rj i = .ok w) :
    tblFresh m b i = true := by
  unfold tblFreshE at h; split at h
  · assumption
  · split at h <;> cases h

/-- **A rejected read is the twin's undefined index**: `tblGetE` fails with a class other than
`0` only on an id the table does not bind. -/
theorem TblR.getE_rej (m : Mem) (b : ArrId) (t : ConLeche.Frontend.IdTable (Idx k)) (h : TblR m b t)
    {rj i : Word} {e : Err} (he : tblGetE m b rj i = .error e) (hc : e.cls ≠ 0) :
    e = .abort rj ∧ t.get? i.toNat = none ∧ i ≠ TOMB := by
  unfold tblGetE at he; split at he
  · cases he
  split at he
  · cases he; rename_i hf; exact ⟨rfl, h.fresh m b t i hf, tblFresh_ne_tomb i hf⟩
  · cases he; exact absurd Err.cls_oob hc

/-- **A rejected test is the twin's rebound index**: `tblFreshE` fails with a class other than
`0` only on an id the table binds. -/
theorem TblR.freshE_rej (m : Mem) (b : ArrId) (t : ConLeche.Frontend.IdTable (Idx k)) (h : TblR m b t)
    {rj i : Word} {e : Err} (he : tblFreshE m b rj i = .error e) (hc : e.cls ≠ 0) :
    e = .abort rj ∧ (t.get? i.toNat).isSome = true ∧ i ≠ TOMB := by
  unfold tblFreshE at he; split at he
  · cases he
  split at he
  · cases he
    rename_i hb
    unfold tblBound at hb
    by_cases hs : i < szW m b
    · exact ⟨rfl, by rw [(h.dense i hs).1]; rfl, ne_tomb_of_lt hs⟩
    · have hok : tblOK m b i = true := by
        simp only [hs, decide_false, Bool.false_or] at hb
        unfold tblOK; simp only [hs, ↓reduceIte]; exact hb
      exact ⟨rfl, by rw [(h.read m b t i hok).1]; rfl, tblOK_ne_tomb i hok⟩
  · cases he; exact absurd Err.cls_oob hc

/-- What `tblOK`, `tblW`, `tblFresh` read of table `b`. -/
structure TblSame (m m' : Mem) (b : ArrId) : Prop where
  d : m'.arr64 b = m.arr64 b
  s : m'.arr64 (spArr b) = m.arr64 (spArr b)
  z : rdW (m'.arr64 CTL) (szC b) = rdW (m.arr64 CTL) (szC b)
  e : rdW (m'.arr64 CTL) (spS b).cs = rdW (m.arr64 CTL) (spS b).cs

theorem TblSame.of_frameD {A : List TieredArray} {C : List Word} {m m' : Mem} {b : ArrId}
    (hf : MemFrame A C m m') (hb : TblIx b) (hbA : (b : TieredArray) ∉ A) (hb8 : (spArr b : TieredArray) ∉ A) (hzC : szC b ∉ C)
    (heC : (spS b).cs ∉ C) : TblSame m m' b :=
  ⟨hf.arr b hbA (by rcases hb with rfl | rfl | rfl <;> decide),
    hf.arr _ hb8 (by rcases hb with rfl | rfl | rfl <;> decide), hf.ctl _ hzC, hf.ctl _ heC⟩

/-- Table `b`'s arrays and all of `CTL` unchanged. -/
theorem TblSame.of_eq {m m' : Mem} {b : ArrId} (h : m'.arr64 b = m.arr64 b)
    (h8 : m'.arr64 (spArr b) = m.arr64 (spArr b)) (hc : m'.arr64 CTL = m.arr64 CTL) :
    TblSame m m' b := ⟨h, h8, by rw [hc], by rw [hc]⟩

/-- Table `b`'s arrays and `CTL` words are outside a frame of arrays outside `idArrs` and `CTL`
words outside `idCtl`. -/
theorem tbl_apart {A : List TieredArray} {C : List Word} {b : ArrId} (hb : TblIx b)
    (hA : ∀ x ∈ A, x ∉ idArrs) (hC : ∀ x ∈ C, x ∉ idCtl) :
    (b : TieredArray) ∉ A ∧ (spArr b : TieredArray) ∉ A ∧ szC b ∉ C ∧ (spS b).cs ∉ C :=
  ⟨fun h => by have := hA b h; revert this; rcases hb with rfl | rfl | rfl <;> simp [idArrs, NID, LID, EID, NIDS, LIDS, EIDS],
    fun h => by have := hA _ h; revert this; rcases hb with rfl | rfl | rfl <;> simp [idArrs, spArr, NID, LID, EID, NIDS, LIDS, EIDS],
    fun h => by have := hC _ h; rcases hb with rfl | rfl | rfl <;> simp [szC, idCtl] at this,
    fun h => by have := hC _ h; rcases hb with rfl | rfl | rfl <;> simp [spS, idCtl] at this⟩

theorem TblSame.of_frame {A : List TieredArray} {C : List Word} {m m' : Mem} {b : ArrId}
    (hf : MemFrame A C m m') (hb : TblIx b) (hA : ∀ x ∈ A, x ∉ idArrs)
    (hC : ∀ x ∈ C, x ∉ idCtl) : TblSame m m' b :=
  have h := tbl_apart hb hA hC
  TblSame.of_frameD hf hb h.1 h.2.1 h.2.2.1 h.2.2.2

theorem spF_congr {m m' : Mem} {b : ArrId} (h : TblSame m m' b) (i : Word) :
    spF m' b i = spF m b i := by
  exact mfindG_eq_of (spS b) h.s h.e i 0

theorem szW_congr {m m' : Mem} {b : ArrId} (h : TblSame m m' b) : szW m' b = szW m b := by
  simp only [szW, h.z]

theorem tblOK_congr {m m' : Mem} {b : ArrId} (h : TblSame m m' b) (i : Word) :
    tblOK m' b i = tblOK m b i := by
  unfold tblOK; rw [spF_congr h, szW_congr h, h.d]

theorem tblW_congr {m m' : Mem} {b : ArrId} (h : TblSame m m' b) (i : Word) :
    tblW m' b i = tblW m b i := by
  unfold tblW; rw [spF_congr h, szW_congr h, h.d]; simp only [mvG, spS, h.s]

theorem tblFresh_congr {m m' : Mem} {b : ArrId} (h : TblSame m m' b) (i : Word) :
    tblFresh m' b i = tblFresh m b i := by
  unfold tblFresh; rw [spF_congr h, szW_congr h]

theorem tblGetE_congr {m m' : Mem} {b : ArrId} (h : TblSame m m' b) (rj i : Word) :
    tblGetE m' b rj i = tblGetE m b rj i := by
  unfold tblGetE; rw [tblOK_congr h, tblW_congr h, tblFresh_congr h]

/-- **The relation survives a writer of other arrays and `CTL` words.** -/
theorem TblR.frameD {A : List TieredArray} {C : List Word} {m m' : Mem} {b : ArrId}
    {t : ConLeche.Frontend.IdTable (Idx k)} (h : TblR m b t) (hf : MemFrame A C m m')
    (hb : TblIx b) (hbA : (b : TieredArray) ∉ A) (hb8 : (spArr b : TieredArray) ∉ A) (hzC : szC b ∉ C) (heC : (spS b).cs ∉ C) :
    TblR m' b t := by
  have hS := TblSame.of_frameD hf hb hbA hb8 hzC heC
  have hz : szW m' b = szW m b := szW_congr hS
  obtain ⟨sp, hR, hg⟩ := h.sparse
  refine ⟨by rw [hS.d]; exact h.size, by rw [hf.size]; exact h.ctl, by rw [hz, hS.d]; exact h.sz,
    fun i hi => ?_, ⟨sp, ?_, ?_⟩⟩
  · rw [hS.d]; exact h.dense i (hz ▸ hi)
  · exact memoRV_frame (spS b) (spS_wf b hb) idKey hVR A C hb8 heC m m' hf (fun _ _ h => h) sp hR
  · intro i hi; exact hg i (hz ▸ hi)

/-- **The relation survives a writer of arrays outside `idArrs` and `CTL` words outside `idCtl`.** -/
theorem TblR.frame {A : List TieredArray} {C : List Word} {m m' : Mem} {b : ArrId}
    {t : ConLeche.Frontend.IdTable (Idx k)} (h : TblR m b t) (hf : MemFrame A C m m')
    (hb : TblIx b) (hA : ∀ x ∈ A, x ∉ idArrs) (hC : ∀ x ∈ C, x ∉ idCtl) :
    TblR m' b t :=
  have ha := tbl_apart hb hA hC
  h.frameD hf hb ha.1 ha.2.1 ha.2.2.1 ha.2.2.2

/-- **All-zero tables represent the empty table.** -/
theorem TblR.zero (m : Mem) (b : ArrId) (hb : TblIx b) (hz : ∀ b x, rdW (m.arr64 b) x = 0)
    (hs : (m.arr64 b).size < 2 ^ 63) (hctl : 73 ≤ (m.arr64 CTL).size) :
    TblR m b ({} : ConLeche.Frontend.IdTable (Idx k)) := by
  have hz0 : szW m b = 0 := hz _ _
  refine ⟨hs, by rcases hb with rfl | rfl | rfl <;> simp [szC] <;> omega, by rw [hz0]; simp,
    fun i hi => by rw [hz0] at hi; exact absurd hi (by simp), ⟨∅, ?_, fun i _ => by
      simp [ConLeche.Frontend.IdTable.get?]⟩⟩
  exact memoRV_zero (spS b) idKey hVR m hz (by rcases hb with rfl | rfl | rfl <;> simp [spS] <;> omega)

/-- The arrays and `CTL` words `tbl_put` writes. -/
theorem tblPutW_frame {m m' : Mem} {b : ArrId} (hb : TblIx b) {i w : Word}
    (h : tblPutW m b i w = some m') : MemFrame [b, spArr b] [szC b, (spS b).cs + 1] m m' := by
  have hbC : (b : TieredArray) ≠ CTL := by rcases hb with rfl | rfl | rfl <;> decide
  unfold tblPutW at h
  split at h
  · cases h
    exact ((MemFrame.set64 m b hbC _ _).mono (by simp) (by simp)).trans
      ((MemFrame.setCtl _ _ _).mono (by simp) (by simp))
  split at h
  · split at h
    · cases h; exact (MemFrame.set64 m b hbC _ _).mono (by simp) (by simp)
    · cases h
  split at h
  · cases h
  · exact (msetG_frame (spS b) (spS_wf b hb) m m' i 0 w h).mono (by simp [spS]) (by simp)

/-- **`tbl_put` binds the id**: from `t` to the table `t'` that is `t` with `i` bound to `w`. -/
theorem TblR.put {m m' : Mem} {b : ArrId} {t t' : ConLeche.Frontend.IdTable (Idx k)}
    (h : TblR m b t) (hb : TblIx b) (i w : Word) (hw : HW w)
    (hp : tblPutW m b i w = some m')
    (ht' : ∀ j, t'.get? j = if j = i.toNat then some (decI w) else t.get? j) :
    TblR m' b t' := by
  have hbC : (b : TieredArray) ≠ CTL := by rcases hb with rfl | rfl | rfl <;> decide
  have hzs : szC b ≠ (spS b).cs := by rcases hb with rfl | rfl | rfl <;> decide
  have hS := spS_wf b hb
  have hsA : ((spS b).arr : TieredArray) ∉ ([b] : List TieredArray) := by rcases hb with rfl | rfl | rfl <;> decide
  obtain ⟨sp, hR, hg⟩ := h.sparse
  have hsize := h.size
  have hsz := h.sz
  have hctl := h.ctl
  have hsA' : ((spS b).arr : TieredArray) ∉ ([b] : List TieredArray) := hsA
  have hcs : (spS b).cs ∉ ([szC b] : List Word) := by simpa using hzs.symm
  have hcs0 : (spS b).cs ∉ ([] : List Word) := by simp
  unfold tblPutW at hp
  split at hp
  · -- the push at the frontier
    rename_i hc
    cases hp
    generalize hv : dnSet (rdW (m.arr64 b) (i >>> 1)) i w = v
    have hv' : (m.arr64 b).set! (i >>> 1).toNat v =
        (m.arr64 b).set! (i >>> 1).toNat (dnSet (rdW (m.arr64 b) (i >>> 1)) i w) := by rw [hv]
    obtain ⟨hi, hl⟩ := hc
    have hl' : (i >>> 1).toNat < (m.arr64 b).size := by
      have := UInt64.lt_iff_toNat_lt.mp hl; rw [len64_eq, toNat_ofNat_size _ hsize] at this; exact this
    have hl2 := shr1_toNat i
    have hi1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    have hctl' : (szC b).toNat < ((m.set64 b (i >>> 1) v).arr64 CTL).size := by
      rw [L.Mem.size64_set64]; exact hctl
    have hz' : szW ((m.set64 b (i >>> 1) v).set64 CTL (szC b) (i + 1)) b = i + 1 := by
      simp only [szW, rdW_set64, hctl', and_self, ↓reduceIte]
    have hd : ((m.set64 b (i >>> 1) v).set64 CTL (szC b) (i + 1)).arr64 b =
        (m.set64 b (i >>> 1) v).arr64 b :=
      Mem.arr64_set64_ne _ _ _ _ _ hbC
    have hfr : MemFrame [b] [szC b] m ((m.set64 b (i >>> 1) v).set64 CTL (szC b) (i + 1)) :=
      ((MemFrame.set64 m b hbC (i >>> 1) v).mono (by simp) (by simp)).trans
        ((MemFrame.setCtl _ _ _).mono (by simp) (by simp))
    refine ⟨by rw [hd, L.Mem.size64_set64]; exact hsize, by rw [L.Mem.size64_set64, L.Mem.size64_set64]; exact hctl,
      by rw [hz', hd, L.Mem.size64_set64, hi1]; omega, fun j hj => ?_, ⟨sp, ?_, ?_⟩⟩
    · rw [hz', UInt64.lt_iff_toNat_lt, hi1] at hj
      rw [hd, Mem.arr64_set64_same, hv', dnW_set _ _ _ _ hw, ht']
      by_cases hji : j.toNat = i.toNat
      · have : j = i := UInt64.toNat_inj.mp hji
        subst this; simp only [↓reduceIte, hl', and_self]; exact ⟨trivial, hw⟩
      · have hji' : j ≠ i := fun e => hji (by rw [e])
        simp only [hji, ↓reduceIte, hji', false_and]
        exact h.dense j (by rw [UInt64.lt_iff_toNat_lt, ← hi]; omega)
    · exact memoRV_frame (spS b) hS idKey hVR [b] [szC b] hsA' hcs m _ hfr (fun _ _ h => h) sp hR
    · intro j hj
      rw [hz', UInt64.lt_iff_toNat_lt, hi1] at hj
      have hji : j.toNat ≠ i.toNat := by omega
      rw [ht', ite_eq_right hji]
      exact hg j (by rw [UInt64.lt_iff_toNat_lt, ← hi]; omega)
  split at hp
  · -- an overwrite below the frontier
    rename_i hs
    split at hp
    · rename_i hl'
      cases hp
      generalize hv : dnSet (rdW (m.arr64 b) (i >>> 1)) i w = v
      have hv' : (m.arr64 b).set! (i >>> 1).toNat v =
          (m.arr64 b).set! (i >>> 1).toNat (dnSet (rdW (m.arr64 b) (i >>> 1)) i w) := by rw [hv]
      have hz' : szW (m.set64 b (i >>> 1) v) b = szW m b := by
        simp only [szW]; rw [Mem.arr64_set64_ne _ _ _ _ _ (Ne.symm hbC)]
      have hfr : MemFrame [b] [] m (m.set64 b (i >>> 1) v) := MemFrame.set64 m b hbC (i >>> 1) v
      refine ⟨by rw [L.Mem.size64_set64]; exact hsize, by rw [L.Mem.size64_set64]; exact hctl,
        by rw [hz', L.Mem.size64_set64]; exact hsz, fun j hj => ?_, ⟨sp, ?_, ?_⟩⟩
      · rw [hz'] at hj
        rw [Mem.arr64_set64_same, hv', dnW_set _ _ _ _ hw, ht']
        by_cases hji : j.toNat = i.toNat
        · have : j = i := UInt64.toNat_inj.mp hji
          subst this; simp only [↓reduceIte, hl', and_self]; exact ⟨trivial, hw⟩
        · have hji' : j ≠ i := fun e => hji (by rw [e])
          simp only [hji, ↓reduceIte, hji', false_and]
          exact h.dense j hj
      · exact memoRV_frame (spS b) hS idKey hVR [b] [] hsA' hcs0 m _ hfr (fun _ _ h => h) sp hR
      · intro j hj
        rw [hz'] at hj
        have hji : j.toNat ≠ i.toNat := fun e => by
          rw [UInt64.toNat_inj.mp e] at hj; exact hj hs
        rw [ht', ite_eq_right hji]
        exact hg j hj
    · cases hp
  split at hp
  · cases hp
  · -- the sparse map
    rename_i _ hs ht
    have hfr := msetG_frame (spS b) hS m m' i 0 w hp
    have hd : m'.arr64 b = m.arr64 b :=
      hfr.arr b (by rcases hb with rfl | rfl | rfl <;> decide) hbC
    have hz' : szW m' b = szW m b := by
      simp only [szW]
      exact hfr.ctl _ (by rcases hb with rfl | rfl | rfl <;> decide)
    have hR' := memoRV_set (spS b) hS idKey hVR (hVR_stable _) m sp hR i 0 w ⟨ht, rfl⟩ (decI w)
      ⟨rfl, hw⟩ m' hp
    refine ⟨by rw [hd]; exact hsize, by rw [hfr.size]; exact hctl, by rw [hz', hd]; exact hsz,
      fun j hj => ?_, ⟨_, hR', ?_⟩⟩
    · rw [hz'] at hj
      have hji : j.toNat ≠ i.toNat := fun e => by
        rw [UInt64.toNat_inj.mp e] at hj; exact hs hj
      rw [hd, ht', ite_eq_right hji]
      exact h.dense j hj
    · intro j hj
      rw [hz'] at hj
      rw [ht', Std.HashMap.getElem?_insert]
      simp only [idKey, beq_iff_eq]
      by_cases hji : j.toNat = i.toNat
      · simp [hji]
      · rw [ite_eq_right hji, ite_eq_right (Ne.symm hji)]; exact hg j hj

end tbl

/-! ### The dense entries as 32-bit elements

The L code reads and writes a dense entry with the 32-bit primitives (`b⟨0⟩.u32[i]`, the
untiered table's tier 0): element `i` is half `i % 2` of word `i / 2`, which is `dnW`'s half
`i & 1` of word `i >> 1`. -/

theorem shr1_eq_div2 (i : Word) : i >>> 1 = i / 2 := by
  apply UInt64.toNat_inj.mp; rw [shr1_toNat, UInt64.toNat_div]; rfl

theorem lo_half_toNat (z : Word) : ((z >>> 0) &&& (0xFFFFFFFF : Word)).toNat = z.toNat % 2 ^ 32 := by
  rw [show z >>> 0 = z by apply UInt64.toNat_inj.mp; simp]
  exact mask32_toNat z

theorem hi_half_toNat (z : Word) : ((z >>> 32) &&& (0xFFFFFFFF : Word)).toNat = z.toNat / 2 ^ 32 := by
  rw [mask32_toNat, UInt64.toNat_shiftRight]
  have := z.toNat_lt
  simp only [Nat.shiftRight_eq_div_pow]
  show z.toNat / 2 ^ (32 % 64) % 2 ^ 32 = _
  rw [show (32 : Nat) % 64 = 32 from rfl]
  exact Nat.mod_eq_of_lt (by omega)

/-- A dense entry is the 32-bit element of the same index. -/
theorem dnW_eq_half32 (a : Array Word) (i : Word) (h : (i / 2).toNat < a.size) :
    dnW a i = half32 a[(i / 2).toNat] i := by
  have hr : rdW a (i >>> 1) = a[(i / 2).toNat] := by rw [shr1_eq_div2]; exact rdW_eq _ _ _ rfl h
  unfold dnW
  rw [hr]
  apply UInt64.toNat_inj.mp
  rw [half32_toNat]
  rw [dSh_eq]
  split
  · rename_i h0; rw [lo_half_toNat]
  · rename_i h0; rw [hi_half_toNat]

/-- `dnSet` reads back as the two halves it is built from. -/
theorem dnSet_half (w i h sj : Word) (hj : sj = 0 ∨ sj = 32) :
    (dnSet w i h >>> sj) &&& (0xFFFFFFFF : Word) =
      if sj = dSh i then h &&& 0xFFFFFFFF else (w >>> sj) &&& (0xFFFFFFFF : Word) := by
  unfold dnSet
  have hm : h &&& (0xFFFFFFFF : Word) < 0x100000000 := by
    have := mask_lt h; exact UInt64.lt_iff_toNat_lt.mpr (by simpa using this)
  rw [half_core w _ hm _ _ (dSh_cases i) hj]

/-- **The 32-bit store is `dnSet`**: the word with the half of entry `i` replaced. -/
theorem setHalf32_eq_dnSet (w i h : Word) : setHalf32 w i h = dnSet w i h := by
  have a := congrArg UInt64.toNat (dnSet_half w i h 0 (.inl rfl))
  have b := congrArg UInt64.toNat (dnSet_half w i h 32 (.inr rfl))
  rw [lo_half_toNat] at a
  rw [hi_half_toNat] at b
  have hx := (dnSet w i h).toNat_lt
  have hw := w.toNat_lt
  apply UInt64.toNat_inj.mp
  rw [setHalf32_toNat]
  rw [dSh_eq] at a b
  split
  · rename_i h0
    simp only [h0, ite_true, ite_false, show (32 : Word) ≠ 0 by decide] at a b
    rw [mask32_toNat] at a
    rw [hi_half_toNat] at b
    omega
  · rename_i h0
    simp only [h0, ite_true, ite_false, show (0 : Word) ≠ 32 by decide] at a b
    rw [lo_half_toNat] at a
    rw [mask32_toNat] at b
    omega

/-- The 32-bit load of dense entry `i` (tier 0 of the untiered table), as `dnW`. -/
theorem ld32_dn (b : ArrId) (i : Word) :
    L.ld32 (tierA b 0) i = (do
      let m := (← get).mem
      if (i >>> 1).toNat < (m.arr64 b).size then return dnW (m.arr64 b) i else throw .oob) := by
  have e : tierA b 0 = (b : TieredArray) := rfl
  simp only [L.ld32, e, shr1_eq_div2]
  congr 1; funext s
  split
  · rename_i h; rw [dnW_eq_half32 _ _ h]
  · rfl

/-- The 32-bit store of dense entry `i`, as the word store of `dnSet`. -/
theorem st32_dn (b : ArrId) (i v : Word) :
    L.st32 (tierA b 0) i v = (do
      let s ← get
      if (i >>> 1).toNat < (s.mem.arr64 b).size then
        set { s with mem := s.mem.set64 b (i >>> 1) (dnSet (rdW (s.mem.arr64 b) (i >>> 1)) i v) }
      else throw .oob) := by
  have e : tierA b 0 = (b : TieredArray) := rfl
  simp only [L.st32, e, shr1_eq_div2]
  congr 1; funext s
  split
  · rename_i h
    rw [Mem.set32_eq _ _ _ _ h, setHalf32_eq_dnSet, rdW_eq _ _ _ rfl h]
  · rfl


section specs
variable (p : Prog) (b : ArrId) (fnd pt : FnName)
  (hf : p.lookup fnd = some (memoFindG (spS b)))

include hf

theorem tblGetG_spec (rj : Word) (f : FnName) (hp : p.lookup f = some (tblGetG b fnd rj)) (n : Nat) (s₀ : St)
    (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) f [i]
    ⦃fun r s' => s' = s₀ ∧ tblOK s₀.mem b i = true ∧ r = [tblW s₀.mem b i]; ⊤⦄ := by
  rw [invoke_eq _ hp]
  simp only [callFn, tblGetG]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs, ld64, ld32_dn,
      memoFindG_spec (spS b) p fnd hf n] <;> vc_subst <;>
    grind only [lang_grind, arena_grind, tblOK, tblW, szW, spF, mvG, spS, BinOp.eval]

theorem tblFreshG_spec (rj : Word) (f : FnName) (hp : p.lookup f = some (tblFreshG b fnd rj)) (n : Nat)
    (s₀ : St) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) f [i]
    ⦃fun _ s' => s' = s₀ ∧ tblFresh s₀.mem b i = true; ⊤⦄ := by
  rw [invoke_eq _ hp]
  simp only [callFn, tblFreshG]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, arena_grind] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs, ld64,
        memoFindG_spec (spS b) p fnd hf n] <;>
      finish [tblFresh, szW, spF]

end specs

/-! ## The unified specs: both outcomes

The sparse probe is outside the verdict closure (its errors are of class `0` when the program is
closed over `fs`, `Triple.nv`). -/

section specsE
variable (p : Prog) (b : ArrId) (fnd : FnName) (rj : Word) {fs : List FnName}
  (hf : p.lookup fnd = some (memoFindG (spS b))) (hfs : fnd ∈ fs)

include hf hfs

/-- The sparse probe, its errors of class `0` in a program closed over `fs`. -/
theorem spFind_nv (n : Nat) (s₀ : St) (k1 k2 : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) fnd [k1, k2]
    ⦃fun r s' => s' = s₀ ∧ r ≠ [] ∧ r = mfindG (spS b) s₀.mem k1 k2;
     fun e => closedNV p fs = true → NVE e⦄ :=
  L.Triple.nv hfs (memoFindG_spec (spS b) p fnd hf n s₀ k1 k2)

theorem tblGetG_specE (f : FnName) (hp : p.lookup f = some (tblGetG b fnd rj)) (n : Nat)
    (s₀ : St) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) f [i]
    ⦃fun r s' => LocEq s' s₀ ∧ s'.mem = s₀.mem ∧ tblGetE s₀.mem b rj i = .ok (r.headD 0);
     fun ε => closedNV p fs = true → ε.cls ≠ 0 → tblGetE s₀.mem b rj i = .error ε⦄ := by
  rw [invoke_eq _ hp]
  simp only [callFn, tblGetG]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs, ld64, ld32_dn,
      spFind_nv p b fnd hf hfs n] <;> vc_subst <;>
    grind only [lang_grind, arena_grind, tblGetE, tblOK, tblW, tblFresh, szW, spF, mvG, spS,
      BinOp.eval, LocEq]

theorem tblFreshG_specE (f : FnName) (hp : p.lookup f = some (tblFreshG b fnd rj)) (n : Nat)
    (s₀ : St) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) f [i]
    ⦃fun r s' => LocEq s' s₀ ∧ s'.mem = s₀.mem ∧ tblFreshE s₀.mem b rj i = .ok (r.headD 0);
     fun ε => closedNV p fs = true → ε.cls ≠ 0 → tblFreshE s₀.mem b rj i = .error ε⦄ := by
  rw [invoke_eq _ hp]
  simp only [callFn, tblFreshG]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs, ld64,
      spFind_nv p b fnd hf hfs n] <;> vc_subst <;>
    grind only [lang_grind, arena_grind, tblFreshE, tblFresh, tblBound, szW, spF,
      BinOp.eval, LocEq]

end specsE

section specs
variable (p : Prog) (b : ArrId) (fnd pt : FnName)
  (hf : p.lookup fnd = some (memoFindG (spS b)))

include hf

theorem tblPutG_spec (hpt : p.lookup pt = some (memoPutG (spS b))) (f : FnName)
    (hp : p.lookup f = some (tblPutG b fnd pt)) (n : Nat) (s₀ : St) (i h : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) f [i, h]
    ⦃fun _ s' => LocEq s' s₀ ∧ tblPutW s₀.mem b i h = some s'.mem; ⊤⦄ := by
  rw [invoke_eq _ hp]
  simp only [callFn, tblPutG]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, arena_grind] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs, ld64, st64, st32_dn,
        memoFindG_spec (spS b) p fnd hf n, memoPutG_spec (spS b) p pt hpt n] <;>
      finish [tblPutW, szW, msetG, BinOp.eval, St.setLoc]

end specs

end L.Front
