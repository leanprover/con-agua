module

public import ConAgua.Rom.PinReadSpec
public import ConAgua.Rom.DecExpr
import ConAgua.Rom.Dec
import ConAgua.L.WordOff

@[expose] public section

/-!
# The pin-set reader in the decoder direction (lane `romload`)

`intern_pin_sets` (`ConAgua/Rom/PinRead.lean`, model `internPinSetsW`) on the untrusted pin data:
a model run that returns interned **some** variant list `pins` exactly as the twin's
`internPinSets pins` does (`internPinSetsW_dec`). Each pin is one expression at a fresh memo (a
memo reset, then `romExprW_dec`/`dec_child`, as `internExpr e = (internExprGo ∅ e).2`); each
certificate list is a reset, then its expressions at one memo (`internExprList`).

The result in L is `PinSetsR`: the list of 40-word `EREC` records at `CTL[150]` (offset) and
`CTL[151]` (count); a record holds the eight pin handles, then per certificate list its `EREC`
slice `(offset, length)`, then per type-pin list its `EREC` slice `(offset, length)` of `length`
pairs `[name, type]` (a type pin is a name, then its type at a fresh memo, as `internTypePins`). Every allocation is above the record pool's top `CTL[129]`, which only
grows, so a record written early is not overwritten later: the stage's writes are tracked by `EW`
("`EREC` below the old top changed only in `[lo, hi)`").
-/

open ConRon.Arena ConRon.Arena.Frontend ConRon.Bridge ConRon.Bridge.Frontend

namespace L.Rom

open L.Arena L.Ind

/-! ## The relation -/

/-- The variant's pins, in field order. -/
def pinsOf (ip : INatOpPinSet) : List EIdx :=
  [ip.divPin, ip.modPin, ip.gcdPin, ip.landPin, ip.lorPin, ip.xorPin, ip.shiftLeftPin, ip.shiftRightPin]

/-- The variant's certificate lists, in field order. -/
def certsOf (ip : INatOpPinSet) : List (List EIdx) :=
  [ip.divProofs, ip.modProofs, ip.gcdProofs, ip.landProofs, ip.lorProofs, ip.xorProofs,
   ip.shiftLeftProofs, ip.shiftRightProofs]

theorem certsOf_length (ip : INatOpPinSet) : (certsOf ip).length = 8 := rfl

/-- The variant's type-pin lists, in field order. -/
def tpinsOf (ip : INatOpPinSet) : List (List (NIdx × EIdx)) :=
  [ip.divTypePins, ip.modTypePins, ip.gcdTypePins, ip.landTypePins, ip.lorTypePins, ip.xorTypePins,
   ip.shiftLeftTypePins, ip.shiftRightTypePins]

theorem tpinsOf_length (ip : INatOpPinSet) : (tpinsOf ip).length = 8 := rfl

/-- The literal certificates' pins (`String`'s, `String.ofList`'s). -/
def litPinsOf (ip : INatOpPinSet) : List EIdx := [ip.stringPin, ip.ofListPin]

/-- The literal certificates' lists. -/
def litCertsOf (ip : INatOpPinSet) : List (List EIdx) :=
  [ip.stringProofs, ip.ofListProofs, ip.charOfNatProofs]

theorem litCertsOf_length (ip : INatOpPinSet) : (litCertsOf ip).length = 3 := rfl

/-- The literal certificates' type-pin lists. -/
def litTpinsOf (ip : INatOpPinSet) : List (List (NIdx × EIdx)) :=
  [ip.stringTypePins, ip.ofListTypePins, ip.charOfNatTypePins]

theorem litTpinsOf_length (ip : INatOpPinSet) : (litTpinsOf ip).length = 3 := rfl

/-- **An `EREC` slice holds the handles `hs`**: `l` words at `o`, below the pool's top. -/
def SliceR (mem : Mem) (o l : Word) (hs : List EIdx) : Prop :=
  o.toNat + l.toNat ≤ erTop mem ∧ l.toNat = hs.length ∧
  ∀ i (hi : i < hs.length), rdW (mem.arr64 EREC) (o + UInt64.ofNat i) = hs[i].word.toUInt64

/-- Certificate list `j` of the record at `r`: the slice whose offset and length are at
`r + 8 + 2j`, `r + 9 + 2j`. -/
def HdrR (mem : Mem) (r : Word) (j : Nat) (hs : List EIdx) : Prop :=
  SliceR mem (rdW (mem.arr64 EREC) (r + 8 + 2 * UInt64.ofNat j))
    (rdW (mem.arr64 EREC) (r + 9 + 2 * UInt64.ofNat j)) hs

/-- **An `EREC` slice holds the type pins `ps`**: `l` pairs at `o` (the name at `o + 2i`, the type
at `o + 2i + 1`), below the pool's top. -/
def TPinsR (mem : Mem) (o l : Word) (ps : List (NIdx × EIdx)) : Prop :=
  o.toNat + 2 * l.toNat ≤ erTop mem ∧ l.toNat = ps.length ∧
  ∀ i (hi : i < ps.length),
    rdW (mem.arr64 EREC) (o + 2 * UInt64.ofNat i) = ps[i].1.word.toUInt64 ∧
    rdW (mem.arr64 EREC) (o + 2 * UInt64.ofNat i + 1) = ps[i].2.word.toUInt64

/-- Type-pin list `j` of the record at `r`: the slice whose offset and length are at
`r + 24 + 2j`, `r + 25 + 2j`. -/
def THdrR (mem : Mem) (r : Word) (j : Nat) (ps : List (NIdx × EIdx)) : Prop :=
  TPinsR mem (rdW (mem.arr64 EREC) (r + 24 + 2 * UInt64.ofNat j))
    (rdW (mem.arr64 EREC) (r + 25 + 2 * UInt64.ofNat j)) ps

/-- **The literal certificates' fields of the record at `r`**: the two pins at `r + 40`, `r + 41`;
certificate list `j`'s slice at `r + 42 + 2j`, `r + 43 + 2j` (list `5 + j` of base `r + 24`); type-pin
list `j`'s at `r + 48 + 2j`, `r + 49 + 2j` (type-pin list `5 + j` of base `r + 14`). -/
def PinSetLitR (mem : Mem) (r : Word) (ip : INatOpPinSet) : Prop :=
  SliceR mem (r + 40) 2 (litPinsOf ip) ∧
  (∀ j (hj : j < 3), HdrR mem (r + 24) (5 + j) ((litCertsOf ip)[j]'(by rw [litCertsOf_length]; exact hj))) ∧
  ∀ j (hj : j < 3), THdrR mem (r + 14) (5 + j) ((litTpinsOf ip)[j]'(by rw [litTpinsOf_length]; exact hj))

/-- **The variant `ip` in the 54-word record at `r`** (pins at `r + 0 ‥ 7`; certificate list `j`'s
slice `(off, len)` at `r + 8 + 2j`, `r + 9 + 2j`; type-pin list `j`'s at `r + 24 + 2j`,
`r + 25 + 2j`; the literal certificates' fields at `r + 40 ‥ 53`, `PinSetLitR`); handle words are
`x.word.toUInt64`. Everything is below the pool's top. -/
def PinSetR (mem : Mem) (r : Word) (ip : INatOpPinSet) : Prop :=
  r.toNat + 54 ≤ erTop mem ∧ SliceR mem r 8 (pinsOf ip) ∧
  (∀ j (hj : j < 8), HdrR mem r j ((certsOf ip)[j]'(by rw [certsOf_length]; exact hj))) ∧
  (∀ j (hj : j < 8), THdrR mem r j ((tpinsOf ip)[j]'(by rw [tpinsOf_length]; exact hj))) ∧
  PinSetLitR mem r ip

/-- **The interned variant list**: `CTL[151]` records, their pointers at `EREC[CTL[150] ‥]`. -/
def PinSetsR (mem : Mem) (ips : List INatOpPinSet) : Prop :=
  (rdW (mem.arr64 CTL) 151).toNat = ips.length ∧
  (rdW (mem.arr64 CTL) 150).toNat + ips.length ≤ erTop mem ∧ ∀ k (hk : k < ips.length),
    PinSetR mem (rdW (mem.arr64 EREC) (rdW (mem.arr64 CTL) 150 + UInt64.ofNat k)) ips[k]

/-- The frame of the stage: the record pool, its top, the variant list's header, and the
expression reader's frame. -/
def PinsA : List TieredArray := (EREC : TieredArray) :: ExprA
def PinsC : List Word := 129 :: 150 :: 151 :: ExprC

/-! ## Word arithmetic -/

/-! ## `EW`: what a step wrote in `EREC` -/

/-- **`EREC` below `m`'s top changed only in `[lo, hi)`**; the top did not go down; the
variant list's header `CTL[150]`, `CTL[151]` unchanged. -/
structure EW (lo hi : Nat) (m m' : Mem) : Prop where
  top : erTop m ≤ erTop m'
  low : ∀ i, i < erTop m → (i < lo ∨ hi ≤ i) → (m'.arr64 EREC)[i]? = (m.arr64 EREC)[i]?
  size : (m'.arr64 EREC).size = (m.arr64 EREC).size
  c150 : rdW (m'.arr64 CTL) 150 = rdW (m.arr64 CTL) 150
  c151 : rdW (m'.arr64 CTL) 151 = rdW (m.arr64 CTL) 151

theorem EW.refl (lo hi : Nat) (m : Mem) : EW lo hi m m :=
  ⟨Nat.le_refl _, fun _ _ _ => rfl, rfl, rfl, rfl⟩

/-- Two steps, the second's window outside the first's frame below the first's top. -/
theorem EW.trans {lo hi lo₂ hi₂ : Nat} {m₁ m₂ m₃ : Mem} (h₁ : EW lo hi m₁ m₂) (h₂ : EW lo₂ hi₂ m₂ m₃)
    (hd : ∀ i, i < erTop m₁ → (i < lo ∨ hi ≤ i) → (i < lo₂ ∨ hi₂ ≤ i)) : EW lo hi m₁ m₃ :=
  ⟨Nat.le_trans h₁.top h₂.top,
   fun i hi' hw => (h₂.low i (Nat.lt_of_lt_of_le hi' h₁.top) (hd i hi' hw)).trans (h₁.low i hi' hw),
   h₂.size.trans h₁.size, h₂.c150.trans h₁.c150, h₂.c151.trans h₁.c151⟩

/-- A frame that keeps `EREC`, its top and the header is an `EW` of any window. -/
theorem EW.frame {A : List TieredArray} {C : List Word} {m m' : Mem} (lo hi : Nat) (hf : MemFrame A C m m')
    (hA : (EREC : TieredArray) ∉ A) (h1 : (129 : Word) ∉ C) (h2 : (150 : Word) ∉ C) (h3 : (151 : Word) ∉ C) :
    EW lo hi m m' := by
  have hE := hf.arr EREC hA (by decide)
  refine ⟨?_, fun i _ _ => by rw [hE], by rw [hE], hf.ctl 150 h2, hf.ctl 151 h3⟩
  simp only [erTop]; rw [hf.ctl 129 h1]; exact Nat.le_refl _

/-- One `EREC` write. -/
theorem EW.set (m : Mem) (x v : Word) : EW x.toNat (x.toNat + 1) m (m.set64 EREC x v) := by
  have hc : (m.set64 EREC x v).arr64 CTL = m.arr64 CTL := Mem.arr64_set64_ne _ _ _ _ _ (by decide)
  refine ⟨by simp only [erTop, hc]; exact Nat.le_refl _, fun i _ hw => ?_, Mem.size_arr64_set64 _ _ _ _,
    by rw [hc], by rw [hc]⟩
  rw [Mem.arr64_set64_same, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  rw [ite_eq_right (by omega)]

/-- **`erec_alloc`**: the old top, raised by `k`, inside `EREC`. -/
theorem erAlloc_ok {m m' : Mem} {k o : Word} (h : erAllocW m k = some (o, m'))
    (hc : 151 < (m.arr64 CTL).size) (hfl : rdW (m.arr64 CTL) 1 = 0) :
    o.toNat = erTop m ∧ erTop m' = o.toNat + k.toNat ∧ o.toNat + k.toNat ≤ (m.arr64 EREC).size ∧
      MemFrame [] [129] m m' ∧ ∀ lo hi, EW lo hi m m' := by
  simp only [erAllocW, hfl, ite_true] at h
  have hmem : erAllocMem m k = m.set64 CTL 129 (rdW (m.arr64 CTL) 129 + k) := by
    simp [erAllocMem, hfl]
  by_cases h1 : m.len64 EREC < rdW (m.arr64 CTL) 129
  · simp [h1] at h
  by_cases h2 : m.len64 EREC - rdW (m.arr64 CTL) 129 < k
  · simp [h1, h2] at h
  simp only [h1, h2, ite_false, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hlen : (m.len64 EREC).toNat = (m.arr64 EREC).size % 2 ^ 64 := by simp [Mem.len64]
  have hml := Nat.mod_le (m.arr64 EREC).size (2 ^ 64)
  have hml2 := Nat.mod_lt (m.arr64 EREC).size (show 2 ^ 64 > 0 by decide)
  have hq : (rdW (m.arr64 CTL) 129).toNat ≤ (m.arr64 EREC).size % 2 ^ 64 := by
    have : ¬ (m.len64 EREC).toNat < (rdW (m.arr64 CTL) 129).toNat := h1
    omega
  have hroom : (rdW (m.arr64 CTL) 129).toNat + k.toNat ≤ (m.arr64 EREC).size % 2 ^ 64 := by
    have : ¬ (m.len64 EREC - rdW (m.arr64 CTL) 129).toNat < k.toNat := h2
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)] at this
    omega
  have hf : MemFrame [] [129] m (erAllocMem m k) := hmem ▸ MemFrame.setCtl m 129 _
  have htop : erTop (erAllocMem m k) = (rdW (m.arr64 CTL) 129).toNat + k.toNat := by
    simp only [erTop, hmem, rdW_set64]
    rw [ite_eq_left ⟨trivial, trivial, by simp; omega⟩, L.toNat_add_of_lt _ _ (by omega)]
  refine ⟨rfl, htop, by omega, hf, fun lo hi => ?_⟩
  have hE : (erAllocMem m k).arr64 EREC = m.arr64 EREC := hf.arr EREC (by simp) (by decide)
  exact ⟨by rw [htop]; simp only [erTop]; omega, fun i _ _ => by rw [hE], by rw [hE],
    hf.ctl 150 (by decide), hf.ctl 151 (by decide)⟩

/-! ## Slices -/

theorem SliceR.nil {m : Mem} {o : Word} (h : o.toNat ≤ erTop m) : SliceR m o 0 [] :=
  ⟨by simpa using h, rfl, fun i hi => by simp at hi⟩

theorem SliceR.frame {m m' : Mem} {o l : Word} {hs : List EIdx} {lo hi : Nat} (h : SliceR m o l hs)
    (hw : EW lo hi m m') (hd : o.toNat + l.toNat ≤ lo ∨ hi ≤ o.toNat) : SliceR m' o l hs := by
  obtain ⟨hb, hl, hv⟩ := h
  refine ⟨Nat.le_trans hb hw.top, hl, fun i hi' => ?_⟩
  have ht := erTop_lt m
  have hx : (o + UInt64.ofNat i).toNat = o.toNat + i := by
    rw [L.toNat_add_of_lt] <;> rw [L.toNat_ofNat_of_lt (by omega)] <;> omega
  rw [← hv i hi', rdW, rdW, hx, hw.low _ (by omega) (by omega)]

/-- A slice: its first word, then the rest. -/
theorem SliceR.cons {m : Mem} {o o' l l' : Word} {h : EIdx} {hs : List EIdx}
    (h₁ : rdW (m.arr64 EREC) o = h.word.toUInt64) (h₂ : SliceR m o' l hs) (ho : o' = o + 1)
    (hl : l'.toNat = l.toNat + 1) (hb : o.toNat + 1 ≤ erTop m) : SliceR m o l' (h :: hs) := by
  obtain ⟨hb2, hl2, hv⟩ := h₂
  have ht := erTop_lt m
  have ho' : o'.toNat = o.toNat + 1 := by subst ho; rw [L.toNat_add_of_lt _ _ (by simp; omega)]; simp
  refine ⟨by omega, by simp; omega, fun i hi => ?_⟩
  cases i with
  | zero => simpa using h₁
  | succ i =>
    have := hv i (by simpa using hi)
    rw [ho] at this
    simp only [List.getElem_cons_succ]
    rw [← this]
    congr 1
    rw [UInt64.ofNat_add, UInt64.ofNat_one]; ac_rfl

/-! ## The invariants -/

/-- The stage's invariant between expressions (no memo). -/
structure SInv (mem : Mem) (a : AState) : Prop where
  arena : ArenaD mem a
  rset : RsetR mem
  ok : StateOK a
  stk : (stkTop mem).toNat < 2 ^ 61
  ctl : 151 < (mem.arr64 CTL).size
  top : erTop mem ≤ (mem.arr64 EREC).size
  /-- The pool's mode (lane tierpool). -/
  mode : ModeOK mem
  /-- The scratch flag is off (the pin sets are built at startup): `erec_alloc` allocates in
  `EREC`'s tier 0. -/
  flag : rdW (mem.arr64 CTL) 1 = 0
  /-- `EREC`'s tier 0 is addressable by a tagged address (`erec_put` at tier 0). -/
  cap : (mem.arr64 EREC).size < 2 ^ 40

theorem SInv.lo {mem : Mem} {a : AState} (inv : SInv mem a) {x : Word} (h : x.toNat < erTop mem)
    (m : Mem) (v : Word) : erecPutMem m x v = m.set64 EREC x v :=
  erecPutMem_lo m x v (by have := inv.top; have := inv.cap; omega)

theorem hiA : ∀ b ∈ ([EREC] : List TieredArray), InHigh b := by decide
theorem hiC : ∀ x ∈ ([129, 150, 151] : List Word), 64 ≤ x.toNat := by simp
theorem hiC' : ∀ x ∈ ([132, 148, 149] : List Word), 64 ≤ x.toNat := by simp

/-- The decoder's invariant across the record pool's writes. -/
theorem DecInv.frameE {mem mem' : Mem} {a : AState} {seen : List ConLeche.Expr} {m : EMemo}
    (inv : DecInv mem a seen m) (hf : MemFrame [EREC] [129, 150, 151] mem mem') : DecInv mem' a seen m :=
  ⟨L.Arena.ArenaD.frameHi hf hiA hiC inv.arena,
   inv.memo.of_eq (hf.arr RMEMO (by decide) (by decide)) (hf.ctl 132 (by decide)) (hf.size CTL),
   inv.nodup, inv.comp, inv.fits, inv.rset.frame hf (by decide) (by decide) (by decide) (by decide),
   inv.ok, inv.emok, by simp only [stkTop]; rw [hf.ctl 131 (by decide)]; exact inv.stk,
   by rw [hf.size CTL]; exact inv.ctl, inv.mode.frame hf (by decide) (by decide)⟩

theorem SInv.frameE {mem mem' : Mem} {a : AState} (inv : SInv mem a)
    (hf : MemFrame [EREC] [129, 150, 151] mem mem') (ht : erTop mem' ≤ (mem'.arr64 EREC).size) :
    SInv mem' a :=
  ⟨L.Arena.ArenaD.frameHi hf hiA hiC inv.arena,
   inv.rset.frame hf (by decide) (by decide) (by decide) (by decide),
   inv.ok, by simp only [stkTop]; rw [hf.ctl 131 (by decide)]; exact inv.stk,
   by rw [hf.size CTL]; exact inv.ctl, ht, inv.mode.frame hf (by decide) (by decide),
   by rw [hf.ctl 1 (by decide)]; exact inv.flag, by rw [hf.size EREC]; exact inv.cap⟩

/-- The scratch flag word is the twin's `scratchOn` (`ConsR.flag` of the sorts' table): a step
that keeps `scratchOn` keeps the flag off. -/
theorem flag_of_scratch {mem mem' : Mem} {a a' : AState} (hA : ArenaR mem a) (hA' : ArenaR mem' a')
    (hsc : a'.store.scratchOn = a.store.scratchOn) (hfl : rdW (mem.arr64 CTL) 1 = 0) :
    rdW (mem'.arr64 CTL) 1 = 0 := by
  have h1 := ConsR.flag hA.sort; have h2 := ConsR.flag hA'.sort
  rw [hsc, ← h1, hfl] at h2
  simpa using h2

/-- The scratch flag word is off when the twin's scratch tier is. -/
theorem flag_of_off {mem : Mem} {a : AState} (hA : ArenaR mem a) (h : a.store.scratchOn = false) :
    rdW (mem.arr64 CTL) 1 = 0 := by
  have h1 := ConsR.flag hA.sort
  rw [h] at h1; simpa using h1

/-- After an expression: the decoder's invariant, sizes and top as before. -/
theorem SInv.of_dec {mem mem' : Mem} {a a' : AState} {seen : List ConLeche.Expr} {m : EMemo}
    (inv : SInv mem a) (hd : DecInv mem' a' seen m) (hf : MemFrame PinsA ExprC mem mem')
    (hsc : a'.store.scratchOn = a.store.scratchOn) : SInv mem' a' :=
  ⟨hd.arena, hd.rset, hd.ok, hd.stk, by rw [hf.size CTL]; exact inv.ctl, by
    simp only [erTop]; rw [hf.ctl 129 (by decide), hf.size EREC]; exact inv.top, hd.mode,
    flag_of_scratch inv.arena.base hd.arena.base hsc inv.flag, by rw [hf.size EREC]; exact inv.cap⟩

/-- An expression list's interning keeps `scratchOn` (`IStepS.scratch`). -/
theorem scratch_of_list {es : List ConLeche.Expr} {m m' : EMemo} {hs : List EIdx} {a a' : AState}
    (hok : StateOK a) (hm : EMemoOK a.store m)
    (h : (Frontend.internExprList m es).run a = .ok ((m', hs), a')) :
    a'.store.scratchOn = a.store.scratchOn :=
  (ConRon.Bridge.Frontend.internExprList_sstep es hok hm h).1.scratch

/-- A memo reset: the decoder's invariant at the empty memo. -/
theorem SInv.reset {mem : Mem} {a : AState} (inv : SInv mem a) (hok : rclearOK mem) :
    DecInv (resetMem mem) a [] (∅ : EMemo) :=
  ⟨L.Arena.ArenaD.frameHi (resetMem_frame1 mem) (by simp) hiC' inv.arena,
   MemoR.fresh mem (by have := inv.ctl; omega), List.nodup_nil, by simp, by simp,
   RsetR.reset inv.rset hok, inv.ok, EMemoOK.empty _, by rw [resetMem_stk]; exact inv.stk,
   by rw [(resetMem_frame1 mem).size CTL]; have := inv.ctl; omega,
   (memFrame_top (resetMem_frame1 mem) (by decide)).mode inv.arena.base.lit.1 inv.mode⟩

theorem resetMem_EW (lo hi : Nat) (mem : Mem) : EW lo hi mem (resetMem mem) :=
  EW.frame lo hi (resetMem_frame1 mem) (by simp) (by decide) (by decide) (by decide)

theorem resetMem_top (mem : Mem) : erTop (resetMem mem) = erTop mem := by
  simp only [erTop]; rw [(resetMem_frame1 mem).ctl 129 (by decide)]

theorem resetMem_size (mem : Mem) : ((resetMem mem).arr64 EREC).size = (mem.arr64 EREC).size :=
  (resetMem_frame1 mem).size EREC

theorem frame_set (m : Mem) (x v : Word) : MemFrame [EREC] [129, 150, 151] m (m.set64 EREC x v) :=
  (MemFrame.set64 m EREC (by decide) x v).mono (by simp) (by simp)

theorem frame_pins_set (m : Mem) (x v : Word) : MemFrame PinsA PinsC m (m.set64 EREC x v) :=
  (MemFrame.set64 m EREC (by decide) x v).mono (by simp [PinsA]) (by simp)

theorem frame_pins_expr {m m' : Mem} (h : MemFrame ExprA ExprC m m') : MemFrame PinsA PinsC m m' :=
  h.mono (fun b hb => by simp [PinsA, hb]) (fun x hx => by simp [PinsC, hx])

theorem frame_pins_reset (m : Mem) : MemFrame PinsA PinsC m (resetMem m) :=
  frame_pins_expr (resetMem_frame m)

theorem erec_notin : (EREC : TieredArray) ∉ ExprA := by decide

theorem c_notin (x : Word) (hx : 64 ≤ x.toNat) (h1 : x ≠ 132) (h2 : x ≠ 148) (h3 : x ≠ 149)
    (h4 : x ≠ 131) : x ∉ ExprC := by
  simp only [ExprC, RomC, List.mem_cons, not_or]
  exact ⟨h1, h2, h3, h4, not_mem_storeC x hx⟩

theorem EW.expr {m m' : Mem} (lo hi : Nat) (hf : MemFrame ExprA ExprC m m') : EW lo hi m m' :=
  EW.frame lo hi hf erec_notin (c_notin _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (c_notin _ (by decide) (by decide) (by decide) (by decide) (by decide))
    (c_notin _ (by decide) (by decide) (by decide) (by decide) (by decide))

theorem expr_top {m m' : Mem} (hf : MemFrame ExprA ExprC m m') : erTop m' = erTop m := by
  simp only [erTop]
  rw [hf.ctl 129 (c_notin _ (by decide) (by decide) (by decide) (by decide) (by decide))]

/-- An `EREC` write in bounds reads back. -/
theorem rdW_setE (m : Mem) (x v : Word) (hx : x.toNat < (m.arr64 EREC).size) :
    rdW ((m.set64 EREC x v).arr64 EREC) x = v := by
  rw [rdW_set64]; simp [hx]

theorem EW.get {lo hi : Nat} {m m' : Mem} (hw : EW lo hi m m') (x : Word) (hx : x.toNat < erTop m)
    (hd : x.toNat < lo ∨ hi ≤ x.toNat) : rdW (m'.arr64 EREC) x = rdW (m.arr64 EREC) x := by
  rw [rdW, rdW, hw.low _ hx hd]

theorem sub8 {k : Word} (hk : k.toNat ≤ 8) : (8 - k).toNat = 8 - k.toNat := by
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simpa using hk)]; simp

theorem succN {k : Word} (hk : k.toNat < 8) : (k + 1).toNat = k.toNat + 1 := L.toNat_add_of_lt _ _ (by simp; omega)

theorem hdrIdx {r j : Word} (hr : r.toNat + 24 < 2 ^ 64) (hj : j.toNat < 8) :
    (r + 8 + 2 * j).toNat = r.toNat + 8 + 2 * j.toNat ∧ (r + 9 + 2 * j).toNat = r.toNat + 9 + 2 * j.toNat := by
  simp only [UInt64.toNat_add, UInt64.toNat_mul]
  simp only [UInt64.reduceToNat]
  omega

theorem thdrIdx {r j : Word} (hr : r.toNat + 40 < 2 ^ 64) (hj : j.toNat < 8) :
    (r + 24 + 2 * j).toNat = r.toNat + 24 + 2 * j.toNat ∧
      (r + 25 + 2 * j).toNat = r.toNat + 25 + 2 * j.toNat := by
  simp only [UInt64.toNat_add, UInt64.toNat_mul]
  simp only [UInt64.reduceToNat]
  omega

/-! ## Type-pin slices -/

theorem TPinsR.nil {m : Mem} {o : Word} (h : o.toNat ≤ erTop m) : TPinsR m o 0 [] :=
  ⟨by simpa using h, rfl, fun i hi => by simp at hi⟩

theorem pairIdx {o : Word} {i : Nat} (h : o.toNat + 2 * i + 2 < 2 ^ 64) :
    (o + 2 * UInt64.ofNat i).toNat = o.toNat + 2 * i ∧
      (o + 2 * UInt64.ofNat i + 1).toNat = o.toNat + 2 * i + 1 := by
  have hi : (UInt64.ofNat i).toNat = i := L.toNat_ofNat_of_lt (by omega)
  have h2 : (2 * UInt64.ofNat i).toNat = 2 * i := by
    rw [UInt64.toNat_mul, hi]; simp only [UInt64.reduceToNat]; omega
  have h3 : (o + 2 * UInt64.ofNat i).toNat = o.toNat + 2 * i := by rw [L.toNat_add_of_lt _ _ (by omega), h2]
  exact ⟨h3, by rw [L.toNat_add_of_lt _ _ (by simp; omega), h3]; simp⟩

theorem TPinsR.frame {m m' : Mem} {o l : Word} {ps : List (NIdx × EIdx)} {lo hi : Nat}
    (h : TPinsR m o l ps) (hw : EW lo hi m m') (hd : o.toNat + 2 * l.toNat ≤ lo ∨ hi ≤ o.toNat) :
    TPinsR m' o l ps := by
  obtain ⟨hb, hl, hv⟩ := h
  refine ⟨Nat.le_trans hb hw.top, hl, fun i hi' => ?_⟩
  have ht := erTop_lt m
  obtain ⟨h0, h1⟩ := pairIdx (o := o) (i := i) (by omega)
  obtain ⟨v0, v1⟩ := hv i hi'
  rw [← v0, ← v1, rdW, rdW, rdW, rdW, h0, h1, hw.low _ (by omega) (by omega),
    hw.low _ (by omega) (by omega)]
  exact ⟨rfl, rfl⟩

/-- A type-pin slice: its first pair, then the rest. -/
theorem TPinsR.cons {m : Mem} {o o' l l' : Word} {x : NIdx × EIdx} {ps : List (NIdx × EIdx)}
    (h₁ : rdW (m.arr64 EREC) o = x.1.word.toUInt64) (h₂ : rdW (m.arr64 EREC) (o + 1) = x.2.word.toUInt64)
    (h₃ : TPinsR m o' l ps) (ho : o' = o + 2) (hl : l'.toNat = l.toNat + 1)
    (hb : o.toNat + 2 ≤ erTop m) : TPinsR m o l' (x :: ps) := by
  obtain ⟨hb2, hl2, hv⟩ := h₃
  have ht := erTop_lt m
  have ho' : o'.toNat = o.toNat + 2 := by subst ho; rw [L.toNat_add_of_lt _ _ (by simp; omega)]; simp
  refine ⟨by omega, by simp; omega, fun i hi => ?_⟩
  cases i with
  | zero => simpa using ⟨h₁, h₂⟩
  | succ i =>
    have := hv i (by simpa using hi)
    rw [ho] at this
    simp only [List.getElem_cons_succ]
    have e : o + 2 + 2 * UInt64.ofNat i = o + 2 * UInt64.ofNat (i + 1) := by
      rw [UInt64.ofNat_add, UInt64.ofNat_one, UInt64.mul_add, UInt64.mul_one]; ac_rfl
    rw [e] at this
    exact this

/-! ## Records kept by a run that only grows the record pool -/

/-- `EREC` below `m`'s top unchanged, the top not lower. -/
def PinEKeep (m m' : Mem) : Prop :=
  erTop m ≤ erTop m' ∧ ∀ i, i < erTop m → (m'.arr64 EREC)[i]? = (m.arr64 EREC)[i]?

theorem PinEKeep.get {m m' : Mem} (h : PinEKeep m m') {x : Word} (hx : x.toNat < erTop m) :
    rdW (m'.arr64 EREC) x = rdW (m.arr64 EREC) x := by
  simp only [rdW, h.2 _ hx]

theorem SliceR.keep {m m' : Mem} {o l : Word} {hs : List EIdx} (h : SliceR m o l hs) (hk : PinEKeep m m') :
    SliceR m' o l hs := by
  obtain ⟨hb, hl, hv⟩ := h
  refine ⟨Nat.le_trans hb hk.1, hl, fun i hi' => ?_⟩
  have ht := erTop_lt m
  have hx : (o + UInt64.ofNat i).toNat = o.toNat + i := by
    rw [L.toNat_add_of_lt] <;> rw [L.toNat_ofNat_of_lt (by omega)] <;> omega
  rw [← hv i hi', hk.get (by rw [hx]; omega)]

theorem TPinsR.keep {m m' : Mem} {o l : Word} {ps : List (NIdx × EIdx)} (h : TPinsR m o l ps)
    (hk : PinEKeep m m') : TPinsR m' o l ps := by
  obtain ⟨hb, hl, hv⟩ := h
  refine ⟨Nat.le_trans hb hk.1, hl, fun i hi' => ?_⟩
  have ht := erTop_lt m
  obtain ⟨h0, h1⟩ := pairIdx (o := o) (i := i) (by omega)
  rw [hk.get (by rw [h0]; omega), hk.get (by rw [h1]; omega)]
  exact hv i hi'

theorem HdrR.keep {m m' : Mem} {r : Word} {j : Nat} {hs : List EIdx} (h : HdrR m r j hs)
    (hj : j < 8) (hb : r.toNat + 24 ≤ erTop m) (hk : PinEKeep m m') : HdrR m' r j hs := by
  have ht := erTop_lt m
  have := hdrIdx (r := r) (j := UInt64.ofNat j) (by omega) (by rw [L.toNat_ofNat_of_lt (by omega)]; exact hj)
  rw [L.toNat_ofNat_of_lt (by omega)] at this
  unfold HdrR at h ⊢
  rw [hk.get (by rw [this.1]; omega), hk.get (by rw [this.2]; omega)]
  exact h.keep hk

theorem THdrR.keep {m m' : Mem} {r : Word} {j : Nat} {ps : List (NIdx × EIdx)} (h : THdrR m r j ps)
    (hj : j < 8) (hb : r.toNat + 40 ≤ erTop m) (hk : PinEKeep m m') : THdrR m' r j ps := by
  have ht := erTop_lt m
  have := thdrIdx (r := r) (j := UInt64.ofNat j) (by omega) (by rw [L.toNat_ofNat_of_lt (by omega)]; exact hj)
  rw [L.toNat_ofNat_of_lt (by omega)] at this
  unfold THdrR at h ⊢
  rw [hk.get (by rw [this.1]; omega), hk.get (by rw [this.2]; omega)]
  exact h.keep hk

theorem PinSetR.keep {m m' : Mem} {r : Word} {ip : INatOpPinSet} (h : PinSetR m r ip)
    (hk : PinEKeep m m') : PinSetR m' r ip := by
  obtain ⟨hb, hp, hc, htp, hlp, hlc, hlt⟩ := h
  have ht := erTop_lt m
  have h24 : (r + 24).toNat = r.toNat + 24 := L.toNat_add_of_lt _ _ (by simp; omega)
  have h14 : (r + 14).toNat = r.toNat + 14 := L.toNat_add_of_lt _ _ (by simp; omega)
  exact ⟨Nat.le_trans hb hk.1, hp.keep hk, fun j hj => (hc j hj).keep hj (by omega) hk,
    fun j hj => (htp j hj).keep hj (by omega) hk, hlp.keep hk,
    fun j hj => (hlc j hj).keep (by omega) (by omega) hk,
    fun j hj => (hlt j hj).keep (by omega) (by omega) hk⟩

/-! ## The twin's runs -/

theorem run_internExpr {e : ConLeche.Expr} {m' : EMemo} {h : EIdx} {a a' : AState}
    (hr : (internExprGo (∅ : EMemo) e).run a = .ok ((m', h), a')) :
    (ConRon.Arena.internExpr e).run a = .ok (h, a') := by
  simp only [ConRon.Arena.internExpr, Frontend.internExpr]
  rw [run_bind_of _ _ _ _ _ hr]; rfl

theorem run_internExprList {es : List ConLeche.Expr} {m' : EMemo} {hs : List EIdx} {a a' : AState}
    (hr : (Frontend.internExprList (∅ : EMemo) es).run a = .ok ((m', hs), a')) :
    (ConRon.Arena.internExprList es).run a = .ok (hs, a') := by
  simp only [ConRon.Arena.internExprList]
  rw [run_bind_of _ _ _ _ _ hr]; rfl

theorem run_list_cons {m m₁ m₂ : EMemo} {e : ConLeche.Expr} {es : List ConLeche.Expr} {h : EIdx}
    {hs : List EIdx} {a a₁ a₂ : AState} (h₁ : (internExprGo m e).run a = .ok ((m₁, h), a₁))
    (h₂ : (Frontend.internExprList m₁ es).run a₁ = .ok ((m₂, hs), a₂)) :
    (Frontend.internExprList m (e :: es)).run a = .ok ((m₂, h :: hs), a₂) := by
  simp only [Frontend.internExprList]
  rw [run_bind_of _ _ _ _ _ h₁]
  show (Frontend.internExprList m₁ es >>= _).run a₁ = _
  rw [run_bind_of _ _ _ _ _ h₂]; rfl

theorem run_list_one {m m' : EMemo} {e : ConLeche.Expr} {x : EIdx} {a a' : AState}
    (h : (Frontend.internExprList m [e]).run a = .ok ((m', [x]), a')) :
    (internExprGo m e).run a = .ok ((m', x), a') := by
  cases hg : (internExprGo m e).run a with
  | error err =>
    have : (Frontend.internExprList m [e]).run a = .error err := by
      simp only [Frontend.internExprList]; rw [StateT.run_bind, hg]; rfl
    rw [this] at h; cases h
  | ok v =>
    obtain ⟨⟨m₁, x₁⟩, a₁⟩ := v
    have h2 : (Frontend.internExprList m₁ []).run a₁ = .ok ((m₁, []), a₁) := rfl
    rw [run_list_cons hg h2] at h
    simp only [Except.ok.injEq, Prod.mk.injEq, List.cons.injEq] at h
    obtain ⟨⟨rfl, rfl, -⟩, rfl⟩ := h
    rfl

theorem run_mapM_cons {α β : Type} {f : α → AM β} {x : α} {xs : List α} {y : β} {ys : List β}
    {a a₁ a₂ : AState} (h₁ : (f x).run a = .ok (y, a₁)) (h₂ : (xs.mapM f).run a₁ = .ok (ys, a₂)) :
    ((x :: xs).mapM f).run a = .ok (y :: ys, a₂) := by
  rw [List.mapM_cons, run_bind_of _ _ _ _ _ h₁, run_bind_of _ _ _ _ _ h₂]; rfl

/-- The pinned expressions of a variant, in field order. -/
def pinsE (ps : ConLeche.NatOpPinSet) : List ConLeche.Expr :=
  [ps.divPin, ps.modPin, ps.gcdPin, ps.landPin, ps.lorPin, ps.xorPin, ps.shiftLeftPin, ps.shiftRightPin]

/-- The certificate lists of a variant, in field order. -/
def certsE (ps : ConLeche.NatOpPinSet) : List (List ConLeche.Expr) :=
  [ps.divProofs, ps.modProofs, ps.gcdProofs, ps.landProofs, ps.lorProofs, ps.xorProofs,
   ps.shiftLeftProofs, ps.shiftRightProofs]

/-- The type-pin lists of a variant, in field order. -/
def tpinsE (ps : ConLeche.NatOpPinSet) : List (List (ConLeche.Name × ConLeche.Expr)) :=
  [ps.divTypePins, ps.modTypePins, ps.gcdTypePins, ps.landTypePins, ps.lorTypePins, ps.xorTypePins,
   ps.shiftLeftTypePins, ps.shiftRightTypePins]

/-- The literal certificates' pins, lists and type-pin lists of a variant. -/
def litPinsE (ps : ConLeche.NatOpPinSet) : List ConLeche.Expr := [ps.stringPin, ps.ofListPin]
def litCertsE (ps : ConLeche.NatOpPinSet) : List (List ConLeche.Expr) :=
  [ps.stringProofs, ps.ofListProofs, ps.charOfNatProofs]
def litTpinsE (ps : ConLeche.NatOpPinSet) : List (List (ConLeche.Name × ConLeche.Expr)) :=
  [ps.stringTypePins, ps.ofListTypePins, ps.charOfNatTypePins]

/-- The record of eight pin handles, eight certificate lists, eight type-pin lists and the literal
certificates' two pins, three lists and three type-pin lists. -/
def mkIP (tc : String) : List EIdx → List (List EIdx) → List EIdx → List (List EIdx) →
    List (List (NIdx × EIdx)) → List (List (NIdx × EIdx)) → INatOpPinSet
  | [h0, h1, h2, h3, h4, h5, h6, h7], [c0, c1, c2, c3, c4, c5, c6, c7], [p0, p1], [d0, d1, d2],
    [t0, t1, t2, t3, t4, t5, t6, t7], [u0, u1, u2] =>
    ⟨tc, h0, h1, h2, h3, h4, h5, h6, h7, p0, p1, c0, c1, c2, c3, c4, c5, c6, c7, d0, d1, d2,
      t0, t1, t2, t3, t4, t5, t6, t7, u0, u1, u2⟩
  | _, _, _, _, _, _ => ⟨tc, decI 0, decI 0, decI 0, decI 0, decI 0, decI 0, decI 0, decI 0, decI 0,
      decI 0, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩

/-- **`internPinSet` is the pins, the lists, the literal pins and lists, the type pins, the literal
type pins.** -/
theorem internPinSet_eq (ps : ConLeche.NatOpPinSet) :
    internPinSet ps = (do
      let hs ← (pinsE ps).mapM ConRon.Arena.internExpr
      let hss ← (certsE ps).mapM ConRon.Arena.internExprList
      let lp ← (litPinsE ps).mapM ConRon.Arena.internExpr
      let lc ← (litCertsE ps).mapM ConRon.Arena.internExprList
      let tss ← (tpinsE ps).mapM internTypePins
      let lt ← (litTpinsE ps).mapM internTypePins
      pure (mkIP ps.toolchain hs hss lp lc tss lt)) := by
  simp only [internPinSet, internPinSetLits, internPinSetTypePins, internPinSetLitTypePins, pinsE,
    certsE, tpinsE, litPinsE, litCertsE, litTpinsE, List.mapM_cons, List.mapM_nil, bind_assoc,
    pure_bind, mkIP]

theorem run_internTypePins_cons {x : ConLeche.Name} {e : ConLeche.Expr}
    {tps : List (ConLeche.Name × ConLeche.Expr)} {n : NIdx} {t : EIdx} {r : List (NIdx × EIdx)}
    {a a₁ a₂ a₃ : AState} (h₁ : (ConRon.Arena.internName x).run a = .ok (n, a₁))
    (h₂ : (ConRon.Arena.internExpr e).run a₁ = .ok (t, a₂)) (h₃ : (internTypePins tps).run a₂ = .ok (r, a₃)) :
    (internTypePins ((x, e) :: tps)).run a = .ok ((n, t) :: r, a₃) := by
  simp only [internTypePins]
  rw [run_bind_of _ _ _ _ _ h₁, run_bind_of _ _ _ _ _ h₂, run_bind_of _ _ _ _ _ h₃]; rfl

theorem len8 {α : Type} (l : List α) (h : l.length = 8) :
    ∃ x0 x1 x2 x3 x4 x5 x6 x7, l = [x0, x1, x2, x3, x4, x5, x6, x7] := by
  match l, h with
  | [x0, x1, x2, x3, x4, x5, x6, x7], _ => exact ⟨x0, x1, x2, x3, x4, x5, x6, x7, rfl⟩

theorem len3 {α : Type} (l : List α) (h : l.length = 3) : ∃ x0 x1 x2, l = [x0, x1, x2] := by
  match l, h with
  | [x0, x1, x2], _ => exact ⟨x0, x1, x2, rfl⟩

theorem len2 {α : Type} (l : List α) (h : l.length = 2) : ∃ x0 x1, l = [x0, x1] := by
  match l, h with
  | [x0, x1], _ => exact ⟨x0, x1, rfl⟩

/-- A variant decoded, in the twin's order: eight pins, eight certificate lists, two literal pins,
three literal lists, eight type-pin lists, three literal type-pin lists, interned as the twin's
`internPinSet` of the variant made of them (any toolchain string). -/
theorem run_internPinSet {es : List ConLeche.Expr} {ess : List (List ConLeche.Expr)}
    {les : List ConLeche.Expr} {less : List (List ConLeche.Expr)}
    {tss : List (List (ConLeche.Name × ConLeche.Expr))} {ltss : List (List (ConLeche.Name × ConLeche.Expr))}
    {hs : List EIdx} {hss : List (List EIdx)} {lhs : List EIdx} {lhss : List (List EIdx)}
    {hts : List (List (NIdx × EIdx))} {lhts : List (List (NIdx × EIdx))}
    {a a₁ a₂ a₃ a₄ a₅ a₆ : AState}
    (he : es.length = 8) (hes : ess.length = 8) (hle : les.length = 2) (hles : less.length = 3)
    (hts8 : tss.length = 8) (hlts : ltss.length = 3)
    (hh : hs.length = 8) (hhs : hss.length = 8) (hlh : lhs.length = 2) (hlhs : lhss.length = 3)
    (hht : hts.length = 8) (hlht : lhts.length = 3)
    (h₁ : (es.mapM ConRon.Arena.internExpr).run a = .ok (hs, a₁))
    (h₂ : (ess.mapM ConRon.Arena.internExprList).run a₁ = .ok (hss, a₂))
    (h₃ : (les.mapM ConRon.Arena.internExpr).run a₂ = .ok (lhs, a₃))
    (h₄ : (less.mapM ConRon.Arena.internExprList).run a₃ = .ok (lhss, a₄))
    (h₅ : (tss.mapM internTypePins).run a₄ = .ok (hts, a₅))
    (h₆ : (ltss.mapM internTypePins).run a₅ = .ok (lhts, a₆)) :
    ∃ (ps : ConLeche.NatOpPinSet) (ip : INatOpPinSet), (internPinSet ps).run a = .ok (ip, a₆) ∧
      pinsOf ip = hs ∧ certsOf ip = hss ∧ tpinsOf ip = hts ∧ litPinsOf ip = lhs ∧
      litCertsOf ip = lhss ∧ litTpinsOf ip = lhts := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, rfl⟩ := len8 es he
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, rfl⟩ := len8 ess hes
  obtain ⟨f0, f1, rfl⟩ := len2 les hle
  obtain ⟨g0, g1, g2, rfl⟩ := len3 less hles
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, rfl⟩ := len8 tss hts8
  obtain ⟨v0, v1, v2, rfl⟩ := len3 ltss hlts
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, rfl⟩ := len8 hs hh
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, rfl⟩ := len8 hss hhs
  obtain ⟨p0, p1, rfl⟩ := len2 lhs hlh
  obtain ⟨d0, d1, d2, rfl⟩ := len3 lhss hlhs
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, rfl⟩ := len8 hts hht
  obtain ⟨w0, w1, w2, rfl⟩ := len3 lhts hlht
  refine ⟨⟨"", e0, e1, e2, e3, e4, e5, e6, e7, f0, f1, s0, s1, s2, s3, s4, s5, s6, s7, g0, g1, g2,
      u0, u1, u2, u3, u4, u5, u6, u7, v0, v1, v2⟩,
    mkIP "" [h0, h1, h2, h3, h4, h5, h6, h7] [c0, c1, c2, c3, c4, c5, c6, c7] [p0, p1] [d0, d1, d2]
      [t0, t1, t2, t3, t4, t5, t6, t7] [w0, w1, w2], ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [internPinSet_eq]
  simp only [pinsE, certsE, tpinsE, litPinsE, litCertsE, litTpinsE]
  rw [run_bind_of _ _ _ _ _ h₁, run_bind_of _ _ _ _ _ h₂, run_bind_of _ _ _ _ _ h₃,
    run_bind_of _ _ _ _ _ h₄, run_bind_of _ _ _ _ _ h₅, run_bind_of _ _ _ _ _ h₆]
  rfl

theorem run_internPinSets_cons {ps : ConLeche.NatOpPinSet} {pins : List ConLeche.NatOpPinSet}
    {ip : INatOpPinSet} {ips : List INatOpPinSet} {a a₁ a₂ : AState}
    (h₁ : (internPinSet ps).run a = .ok (ip, a₁)) (h₂ : (internPinSets pins).run a₁ = .ok (ips, a₂)) :
    (internPinSets (ps :: pins)).run a = .ok (ip :: ips, a₂) := by
  simp only [internPinSets]
  rw [run_bind_of _ _ _ _ _ h₁, run_bind_of _ _ _ _ _ h₂]; rfl

/-! ## Records kept -/

/-- Certificate list `j`'s slice offset at base `r` is at or above `b`. -/
def HdrLow (b : Nat) (mem : Mem) (r : Word) (j : Nat) : Prop :=
  b ≤ (rdW (mem.arr64 EREC) (r + 8 + 2 * UInt64.ofNat j)).toNat

/-- Type-pin list `j`'s slice offset at base `r` is at or above `b`. -/
def THdrLow (b : Nat) (mem : Mem) (r : Word) (j : Nat) : Prop :=
  b ≤ (rdW (mem.arr64 EREC) (r + 24 + 2 * UInt64.ofNat j)).toNat

/-- The record at `r`, its certificate slices and its type-pin slices (the literal certificates'
included) are at or above `b`. -/
def LowB (b : Nat) (mem : Mem) (r : Word) : Prop :=
  b ≤ r.toNat ∧ (∀ j, j < 8 → HdrLow b mem r j) ∧ (∀ j, j < 8 → THdrLow b mem r j) ∧
    (∀ j, j < 3 → HdrLow b mem (r + 24) (5 + j)) ∧ ∀ j, j < 3 → THdrLow b mem (r + 14) (5 + j)

theorem LowB.mono {b b' : Nat} {mem : Mem} {r : Word} (h : LowB b mem r) (hb : b' ≤ b) :
    LowB b' mem r := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  unfold HdrLow at h1 h3
  unfold THdrLow at h2 h4
  exact ⟨by omega, fun j hj => by have := h1 j hj; unfold HdrLow; omega,
    fun j hj => by have := h2 j hj; unfold THdrLow; omega,
    fun j hj => by have := h3 j hj; unfold HdrLow; omega,
    fun j hj => by have := h4 j hj; unfold THdrLow; omega⟩

/-- **A certificate header is kept by writes that miss its two words and lie below its slice.** -/
theorem HdrR.frameAt {m m' : Mem} {r : Word} {j : Nat} {hs : List EIdx} {lo hi : Nat}
    (h : HdrR m r j hs) (hj : j < 8) (htop : r.toNat + 24 ≤ erTop m)
    (hd : r.toNat + 10 + 2 * j ≤ lo ∨ hi ≤ r.toNat + 8 + 2 * j)
    (hsl : hi ≤ (rdW (m.arr64 EREC) (r + 8 + 2 * UInt64.ofNat j)).toNat) (hw : EW lo hi m m') :
    HdrR m' r j hs ∧
      rdW (m'.arr64 EREC) (r + 8 + 2 * UInt64.ofNat j) = rdW (m.arr64 EREC) (r + 8 + 2 * UInt64.ofNat j) := by
  have htl := erTop_lt m
  have := hdrIdx (r := r) (j := UInt64.ofNat j) (by omega) (by rw [L.toNat_ofNat_of_lt (by omega)]; exact hj)
  rw [L.toNat_ofNat_of_lt (by omega)] at this
  have k8 := hw.get (r + 8 + 2 * UInt64.ofNat j) (by omega) (by omega)
  have k9 := hw.get (r + 9 + 2 * UInt64.ofNat j) (by omega) (by omega)
  refine ⟨?_, k8⟩
  unfold HdrR at h ⊢
  rw [k8, k9]
  exact h.frame hw (.inr hsl)

/-- **A type-pin header is kept by writes that miss its two words and lie below its slice.** -/
theorem THdrR.frameAt {m m' : Mem} {r : Word} {j : Nat} {ps : List (NIdx × EIdx)} {lo hi : Nat}
    (h : THdrR m r j ps) (hj : j < 8) (htop : r.toNat + 40 ≤ erTop m)
    (hd : r.toNat + 26 + 2 * j ≤ lo ∨ hi ≤ r.toNat + 24 + 2 * j)
    (hsl : hi ≤ (rdW (m.arr64 EREC) (r + 24 + 2 * UInt64.ofNat j)).toNat) (hw : EW lo hi m m') :
    THdrR m' r j ps ∧
      rdW (m'.arr64 EREC) (r + 24 + 2 * UInt64.ofNat j) = rdW (m.arr64 EREC) (r + 24 + 2 * UInt64.ofNat j) := by
  have htl := erTop_lt m
  have := thdrIdx (r := r) (j := UInt64.ofNat j) (by omega) (by rw [L.toNat_ofNat_of_lt (by omega)]; exact hj)
  rw [L.toNat_ofNat_of_lt (by omega)] at this
  have k8 := hw.get (r + 24 + 2 * UInt64.ofNat j) (by omega) (by omega)
  have k9 := hw.get (r + 25 + 2 * UInt64.ofNat j) (by omega) (by omega)
  refine ⟨?_, k8⟩
  unfold THdrR at h ⊢
  rw [k8, k9]
  exact h.frame hw (.inr hsl)

/-- **A certificate header is kept by writes below it.** -/
theorem HdrR.frameW {m m' : Mem} {r : Word} {j : Nat} {hs : List EIdx} {b lo hi : Nat}
    (h : HdrR m r j hs) (hj : j < 8) (htop : r.toNat + 24 ≤ erTop m) (hr : b ≤ r.toNat)
    (hl : HdrLow b m r j) (hw : EW lo hi m m') (hb : hi ≤ b) :
    HdrR m' r j hs ∧ HdrLow b m' r j := by
  unfold HdrLow at hl ⊢
  obtain ⟨h1, h2⟩ := h.frameAt hj htop (.inr (by omega)) (by omega) hw
  exact ⟨h1, by rw [h2]; exact hl⟩

/-- **A type-pin header is kept by writes below it.** -/
theorem THdrR.frameW {m m' : Mem} {r : Word} {j : Nat} {ps : List (NIdx × EIdx)} {b lo hi : Nat}
    (h : THdrR m r j ps) (hj : j < 8) (htop : r.toNat + 40 ≤ erTop m) (hr : b ≤ r.toNat)
    (hl : THdrLow b m r j) (hw : EW lo hi m m') (hb : hi ≤ b) :
    THdrR m' r j ps ∧ THdrLow b m' r j := by
  unfold THdrLow at hl ⊢
  obtain ⟨h1, h2⟩ := h.frameAt hj htop (.inr (by omega)) (by omega) hw
  exact ⟨h1, by rw [h2]; exact hl⟩

/-- **A record is kept by writes below it.** -/
theorem PinSetR.frame {m m' : Mem} {r : Word} {ip : INatOpPinSet} {b lo hi : Nat} (h : PinSetR m r ip)
    (hl : LowB b m r) (hw : EW lo hi m m') (hb : hi ≤ b) : PinSetR m' r ip ∧ LowB b m' r := by
  obtain ⟨ht, hp, hc, htp, hlp, hlc, hlt⟩ := h
  obtain ⟨hl0, hl1, hl2, hl3, hl4⟩ := hl
  have htl := erTop_lt m
  have h24 : (r + 24).toNat = r.toNat + 24 := L.toNat_add_of_lt _ _ (by simp; omega)
  have h14 : (r + 14).toNat = r.toNat + 14 := L.toNat_add_of_lt _ _ (by simp; omega)
  have h40 : (r + 40).toNat = r.toNat + 40 := L.toNat_add_of_lt _ _ (by simp; omega)
  exact ⟨⟨Nat.le_trans ht hw.top, hp.frame hw (by omega),
      fun j hj => ((hc j hj).frameW hj (by omega) hl0 (hl1 j hj) hw hb).1,
      fun j hj => ((htp j hj).frameW hj (by omega) hl0 (hl2 j hj) hw hb).1,
      hlp.frame hw (by omega),
      fun j hj => ((hlc j hj).frameW (by omega) (by omega) (by omega) (hl3 j hj) hw hb).1,
      fun j hj => ((hlt j hj).frameW (by omega) (by omega) (by omega) (hl4 j hj) hw hb).1⟩,
    hl0, fun j hj => ((hc j hj).frameW hj (by omega) hl0 (hl1 j hj) hw hb).2,
    fun j hj => ((htp j hj).frameW hj (by omega) hl0 (hl2 j hj) hw hb).2,
    fun j hj => ((hlc j hj).frameW (by omega) (by omega) (by omega) (hl3 j hj) hw hb).2,
    fun j hj => ((hlt j hj).frameW (by omega) (by omega) (by omega) (hl4 j hj) hw hb).2⟩

/-! ## `rom_exprs_to` -/

section dec
variable (rom : List UInt8) (hr : RomOK rom)
include hr

/-- **`rom_exprs_to` in the decoder direction**: `k` expressions at the current memo, the twin's
`internExprList` on them, their handles in the slice `(o, k)`. -/
theorem exprsTo_dec : ∀ (n : Nat) (mem : Mem) (a : AState) (seen : List ConLeche.Expr) (m : EMemo)
    (q o k q' : Word) (mem' : Mem), DecInv mem a seen m → o.toNat + k.toNat ≤ erTop mem →
    erTop mem ≤ (mem.arr64 EREC).size → (mem.arr64 EREC).size < 2 ^ 40 →
    romExprsToW rom n mem q o k = some (q', mem') →
    ∃ (es : List ConLeche.Expr) (hs : List EIdx) (m' : EMemo) (a' : AState) (seen' : List ConLeche.Expr),
      (Frontend.internExprList m es).run a = .ok ((m', hs), a') ∧ es.length = k.toNat ∧
      DecInv mem' a' seen' m' ∧ SliceR mem' o k hs ∧ EW o.toNat (o.toNat + k.toNat) mem mem' ∧
      MemFrame PinsA ExprC mem mem' := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ hW; simp [romExprsToW] at hW
  | succ n ih =>
  intro mem a seen m q o k q' mem' inv hb ht hcap hW
  have htl := erTop_lt mem
  by_cases hk : k = 0
  · rw [romExprsToW.arm1 (hc1 := hk)] at hW
    subst hk
    simp only [Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    exact ⟨[], [], m, a, seen, rfl, rfl, inv, SliceR.nil (by simpa using hb), EW.refl _ _ _,
      MemFrame.refl _ _ _⟩
  rw [romExprsToW.arm2 (hc1 := hk)] at hW
  rcases hE : romExprW rom n mem q with _ | ⟨h, q₁, m₁⟩ <;> rw [hE] at hW
  · simp [romExprsToW.k_rom_expr] at hW
  obtain ⟨e, rest, m₂, a₁, -, -, hrun, inv₁, -, -, hlt, -, hf₁⟩ :=
    dec_child rom hr (romExprW_dec rom hr n) inv hE
  have hk1 : 1 ≤ k.toNat := by
    have : k.toNat ≠ 0 := fun h' => hk (UInt64.toNat_inj.mp (by simpa using h'))
    omega
  have hkm : (k - 1).toNat = k.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simpa using hk1)]; simp
  have ho1 : (o + 1).toNat = o.toNat + 1 := L.toNat_add_of_lt _ _ (by simp; omega)
  have ht₁ := expr_top hf₁
  have hs₁ : (m₁.arr64 EREC).size = (mem.arr64 EREC).size := hf₁.size EREC
  rw [romExprsToW.k_rom_expr.arm1 (hc1 := decide_eq_true (erecGuard_lo m₁ o (by omega) (by omega))),
    erecPutMem_lo m₁ o h (by omega)] at hW
  have inv₂ := inv₁.frameE (frame_set m₁ o h)
  have ht₂ : erTop (m₁.set64 EREC o h) = erTop m₁ := by
    simp only [erTop]; rw [Mem.arr64_set64_ne _ _ _ _ _ (by decide)]
  have hs₂ : ((m₁.set64 EREC o h).arr64 EREC).size = (m₁.arr64 EREC).size := Mem.size_arr64_set64 _ _ _ _
  obtain ⟨es, hs, m', a', seen', hrun₂, hlen, inv', hsl, hew, hfr⟩ :=
    ih _ a₁ _ m₂ q₁ (o + 1) (k - 1) q' mem' inv₂ (by omega) (by omega) (by omega) hW
  have h0 : rdW (mem'.arr64 EREC) o = (decI h : EIdx).word.toUInt64 := by
    rw [rdW, hew.low _ (by omega) (by omega), ← rdW, rdW_setE _ _ _ (by omega)]
    exact ((word_decI _ h hlt).mpr rfl).symm
  refine ⟨e :: es, decI h :: hs, m', a', seen', run_list_cons hrun hrun₂, by simp; omega, inv',
    SliceR.cons h0 hsl rfl (by omega) (by have := hsl.1; omega), ?_, ?_⟩
  · exact ((EW.expr _ _ hf₁).trans (EW.set m₁ o h) (by omega)).trans hew (by omega)
  · exact ((hf₁.mono (fun b hb => by simp [PinsA, hb]) (fun _ h => h)).trans
      ((MemFrame.set64 m₁ EREC (by decide) o h).mono (by simp [PinsA]) (by simp))).trans hfr

/-- **`rom_pins_to` in the decoder direction**: pins `k ‥ 7`, each a reset and one expression,
the twin's `internExpr` on each, their handles at `r + k ‥ r + 7`. -/
theorem pinsTo_dec : ∀ (n : Nat) (mem : Mem) (a : AState) (q r k q' : Word) (mem' : Mem),
    SInv mem a → k.toNat ≤ 8 → r.toNat + 8 ≤ erTop mem →
    romPinsToW rom n mem q r k = some (q', mem') →
    ∃ (es : List ConLeche.Expr) (hs : List EIdx) (a' : AState),
      (es.mapM ConRon.Arena.internExpr).run a = .ok (hs, a') ∧ es.length = 8 - k.toNat ∧
      SInv mem' a' ∧ SliceR mem' (r + k) (8 - k) hs ∧ EW (r.toNat + k.toNat) (r.toNat + 8) mem mem' ∧
      MemFrame PinsA PinsC mem mem' := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ hW; simp [romPinsToW] at hW
  | succ n ih =>
  intro mem a q r k q' mem' inv hk hb hW
  have htl := erTop_lt mem
  by_cases h8 : k = 8
  · rw [romPinsToW.arm1 (hc1 := h8)] at hW
    subst h8
    simp only [Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    have : (8 : Word) - 8 = 0 := by decide
    rw [this]
    exact ⟨[], [], a, rfl, by simp, inv, SliceR.nil (by rw [L.toNat_add_of_lt _ _ (by simp; omega)]; simp; omega),
      EW.refl _ _ _, MemFrame.refl _ _ _⟩
  by_cases hc : rclearOK mem
  case neg => rw [romPinsToW_clear (hk := h8) (hc := hc)] at hW; cases hW
  rw [romPinsToW_step (hk := h8) (hc := hc)] at hW
  rcases hX : romExprsToW rom n (resetMem mem) q (r + k) 1 with _ | ⟨q₁, m₁⟩ <;> rw [hX] at hW
  · rw [romPinsToW.k_rom_exprs_to.none] at hW; cases hW
  rw [romPinsToW.k_rom_exprs_to.arm1] at hW
  have hk8 : k.toNat < 8 := by
    have : k.toNat ≠ 8 := fun h' => h8 (UInt64.toNat_inj.mp (by simpa using h'))
    omega
  have hrk : (r + k).toNat = r.toNat + k.toNat := L.toNat_add_of_lt _ _ (by omega)
  obtain ⟨es₁, hs₁, mm, a₁, seen₁, hrun₁, hlen₁, inv₁, hsl₁, hew₁, hfr₁⟩ :=
    exprsTo_dec rom hr n _ a [] ∅ q (r + k) 1 q₁ m₁ (inv.reset hc)
      (by rw [resetMem_top]; simp; omega) (by rw [resetMem_top, resetMem_size]; exact inv.top)
      (by rw [resetMem_size]; exact inv.cap) hX
  obtain ⟨e, rfl⟩ : ∃ e, es₁ = [e] := by
    match es₁, hlen₁ with
    | [e], _ => exact ⟨e, rfl⟩
  have hl₁ := hsl₁.2.1
  obtain ⟨x, rfl⟩ : ∃ x, hs₁ = [x] := by
    match hs₁, hl₁ with
    | [x], _ => exact ⟨x, rfl⟩
  have hrunE := run_internExpr (run_list_one hrun₁)
  have hfm : MemFrame PinsA ExprC mem m₁ :=
    ((resetMem_frame mem).mono (fun b hb => by simp [PinsA, hb]) (fun _ h => h)).trans hfr₁
  have inv₁' : SInv m₁ a₁ := inv.of_dec inv₁ hfm (scratch_of_list inv.ok (EMemoOK.empty _) hrun₁)
  have htop₁ : erTop m₁ = erTop mem := by
    simp only [erTop]; rw [hfm.ctl 129 (by decide)]
  obtain ⟨es, hs, a', hrun₂, hlen, inv', hsl, hew, hfr⟩ :=
    ih m₁ a₁ q₁ r (k + 1) q' mem' inv₁' (by rw [succN hk8]; omega) (by omega) hW
  have h0 : rdW (mem'.arr64 EREC) (r + k) = x.word.toUInt64 := by
    rw [hew.get _ (by omega) (by rw [succN hk8]; omega)]
    have := hsl₁.2.2 0 (by simp)
    simpa using this
  have h8k : (8 - k).toNat = (8 - (k + 1)).toNat + 1 := by
    rw [sub8 (by omega), sub8 (by rw [succN hk8]; omega), succN hk8]; omega
  refine ⟨e :: es, x :: hs, a', run_mapM_cons hrunE hrun₂, by simp [hlen, succN hk8]; omega, inv',
    SliceR.cons h0 hsl (by rw [UInt64.add_assoc]) h8k (by have := hsl.1; have := hew.top; omega), ?_, ?_⟩
  · exact ((resetMem_EW _ _ mem).trans hew₁ (by simp; omega)).trans hew (by rw [succN hk8]; omega)
  · exact ((frame_pins_reset mem).trans
      (hfr₁.mono (fun _ h => h) (fun x hx => by simp [PinsC, hx]))).trans hfr

/-- **`rom_lists_to` in the decoder direction**: certificate lists `j ‥ 7`, each a fresh slice,
a reset and the list's expressions at one memo (the twin's `internExprList`); list `j + i`'s
header at `r + 8 + 2 (j + i)`, its slice above the old top. -/
theorem listsTo_dec : ∀ (n : Nat) (mem : Mem) (a : AState) (q r j q' : Word) (mem' : Mem),
    SInv mem a → j.toNat ≤ 8 → r.toNat + 24 ≤ erTop mem →
    romListsToW rom n mem q r j = some (q', mem') →
    ∃ (ess : List (List ConLeche.Expr)) (hss : List (List EIdx)) (a' : AState),
      (ess.mapM ConRon.Arena.internExprList).run a = .ok (hss, a') ∧ ess.length = 8 - j.toNat ∧
      hss.length = 8 - j.toNat ∧ SInv mem' a' ∧
      (∀ i (hi : i < hss.length), HdrR mem' r (j.toNat + i) hss[i] ∧
        erTop mem ≤ (rdW (mem'.arr64 EREC) (r + 8 + 2 * UInt64.ofNat (j.toNat + i))).toNat) ∧
      EW (r.toNat + 8 + 2 * j.toNat) (r.toNat + 24) mem mem' ∧ MemFrame PinsA PinsC mem mem' := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ hW; simp [romListsToW] at hW
  | succ n ih =>
  intro mem a q r j q' mem' inv hj hb hW
  have htl := erTop_lt mem
  by_cases h8 : j = 8
  · rw [romListsToW.arm1 (hc1 := h8)] at hW
    subst h8
    simp only [Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    exact ⟨[], [], a, rfl, by simp, by simp, inv, fun i hi => by simp at hi, EW.refl _ _ _,
      MemFrame.refl _ _ _⟩
  by_cases hu' : u64OK rom q
  case neg => rw [romListsToW.abort1 (hc1 := h8) (hc2 := by simpa using hu')] at hW; cases hW
  rw [romListsToW_step (hj := h8) (hb := hu')] at hW
  have hj8 : j.toNat < 8 := by
    have : j.toNat ≠ 8 := fun h' => h8 (UInt64.toNat_inj.mp (by simpa using h'))
    omega
  rcases hA : erAllocW mem (u64W rom q) with _ | ⟨o, m₁⟩ <;> rw [hA] at hW
  · rw [romListsToW.k_erec_alloc.none] at hW; cases hW
  generalize hl : u64W rom q = l at hA hW
  obtain ⟨ho, ht₁, hroom, hf₁, hew₁⟩ := erAlloc_ok hA inv.ctl inv.flag
  obtain ⟨hi8, hi9⟩ := hdrIdx (r := r) (j := j) (by omega) hj8
  have hs₁ : (m₁.arr64 EREC).size = (mem.arr64 EREC).size := hf₁.size EREC
  have inv₁ : SInv m₁ a := inv.frameE (hf₁.mono (by simp) (by simp)) (by omega)
  -- the header
  generalize hmA : m₁.set64 EREC (r + 8 + 2 * j) o = mA
  generalize hmh : mA.set64 EREC (r + 9 + 2 * j) l = mh
  have hlh : listHdr m₁ r j o l = mh := by
    rw [← hmh, ← hmA, listHdr, inv₁.lo (x := r + 8 + 2 * j) (by omega), inv₁.lo (x := r + 9 + 2 * j) (by omega)]
  have hcA : mA.arr64 CTL = m₁.arr64 CTL := by rw [← hmA, Mem.arr64_set64_ne _ _ _ _ _ (by decide)]
  have hch : mh.arr64 CTL = mA.arr64 CTL := by rw [← hmh, Mem.arr64_set64_ne _ _ _ _ _ (by decide)]
  have hsA : (mA.arr64 EREC).size = (m₁.arr64 EREC).size := by rw [← hmA, Mem.size_arr64_set64]
  have hsh : (mh.arr64 EREC).size = (mA.arr64 EREC).size := by rw [← hmh, Mem.size_arr64_set64]
  have htA : erTop mA = erTop m₁ := by simp only [erTop, hcA]
  have hth : erTop mh = erTop mA := by simp only [erTop, hch]
  have invA : SInv mA a := inv₁.frameE (by rw [← hmA]; exact frame_set _ _ _) (by omega)
  have invh : SInv mh a := invA.frameE (by rw [← hmh]; exact frame_set _ _ _) (by omega)
  have ewA : EW (r.toNat + 8 + 2 * j.toNat) (r.toNat + 8 + 2 * j.toNat + 1) m₁ mA := by
    rw [← hmA, ← hi8]; exact EW.set _ _ _
  have ewh : EW (r.toNat + 9 + 2 * j.toNat) (r.toNat + 9 + 2 * j.toNat + 1) mA mh := by
    rw [← hmh, ← hi9]; exact EW.set _ _ _
  have hT := inv.top
  have hC := inv.cap
  by_cases hc : rclearOK mh
  case neg =>
    rw [listsK_clear (h8 := by omega) (h8s := by omega) (h9 := by omega) (h9s := by omega)
      (hc := by rw [hlh]; exact hc)] at hW
    cases hW
  rw [listsK_some (h8 := by omega) (h8s := by omega) (h9 := by omega) (h9s := by omega)
    (hc := by rw [hlh]; exact hc), hlh] at hW
  rcases hX : romExprsToW rom n (resetMem mh) (q + 8) o l with _ | ⟨q₁, m₂⟩ <;> rw [hX] at hW
  · rw [romListsToW.k_rom_exprs_to.none] at hW; cases hW
  rw [romListsToW.k_rom_exprs_to.arm1] at hW
  obtain ⟨es, hs, mm, a₁, seen₁, hrun₁, hlen₁, inv₂, hsl₂, hew₂, hfr₂⟩ :=
    exprsTo_dec rom hr n _ a [] ∅ (q + 8) o l q₁ m₂ (invh.reset hc)
      (by rw [resetMem_top]; omega) (by rw [resetMem_top, resetMem_size]; exact invh.top)
      (by rw [resetMem_size]; exact invh.cap) hX
  have hfm : MemFrame PinsA ExprC mh m₂ :=
    ((resetMem_frame mh).mono (fun b hb => by simp [PinsA, hb]) (fun _ h => h)).trans hfr₂
  have inv₂' : SInv m₂ a₁ := invh.of_dec inv₂ hfm (scratch_of_list invh.ok (EMemoOK.empty _) hrun₁)
  have ht₂ : erTop m₂ = erTop mh := by simp only [erTop]; rw [hfm.ctl 129 (by decide)]
  obtain ⟨ess, hss, a', hrun₂, hl1, hl2, inv', hall, hew', hfr'⟩ :=
    ih m₂ a₁ q₁ r (j + 1) q' mem' inv₂' (by rw [succN hj8]; omega) (by omega) hW
  rw [succN hj8] at hl1 hl2 hew'
  -- the header words, kept to the end
  have hEh : EW 0 0 mh (resetMem mh) := resetMem_EW 0 0 mh
  have hkeep : ∀ x : Word, x.toNat < erTop mh → x.toNat < o.toNat →
      x.toNat < r.toNat + 8 + 2 * (j.toNat + 1) → rdW (mem'.arr64 EREC) x = rdW (mh.arr64 EREC) x := by
    intro x hx hxo hxr
    rw [hew'.get _ (by have := hew₂.top; rw [resetMem_top] at this; omega) (by omega),
      hew₂.get _ (by rw [resetMem_top]; omega) (by omega), hEh.get _ hx (by omega)]
  have hv8 : rdW (mem'.arr64 EREC) (r + 8 + 2 * j) = o := by
    rw [hkeep _ (by omega) (by omega) (by omega), ← hmh, rdW_set64, ite_eq_right (by
      intro ⟨_, h', _⟩; have := congrArg UInt64.toNat h'; omega), ← hmA, rdW_setE _ _ _ (by omega)]
  have hv9 : rdW (mem'.arr64 EREC) (r + 9 + 2 * j) = l := by
    rw [hkeep _ (by omega) (by omega) (by omega), ← hmh, rdW_setE _ _ _ (by omega)]
  have hsl' : SliceR mem' o l hs := by
    have := hsl₂.frame hew' (by omega)
    exact this
  refine ⟨es :: ess, hs :: hss, a', run_mapM_cons (run_internExprList hrun₁) hrun₂, by simp; omega,
    by simp; omega, inv', fun i hi => ?_, ?_, ?_⟩
  · cases i with
    | zero =>
      simp only [HdrR, Nat.add_zero, UInt64.ofNat_toNat, List.getElem_cons_zero, hv8, hv9]
      exact ⟨hsl', by omega⟩
    | succ i =>
      have := hall i (by simpa using hi)
      rw [succN hj8, show j.toNat + 1 + i = j.toNat + (i + 1) by omega] at this
      simp only [List.getElem_cons_succ]
      exact ⟨this.1, by have := hew₂.top; rw [resetMem_top] at this; omega⟩
  · have e1 := ((hew₁ (r.toNat + 8 + 2 * j.toNat) (r.toNat + 24)).trans ewA (by omega)).trans ewh
      (by omega)
    have e2 : EW o.toNat (o.toNat + l.toNat) mh m₂ :=
      (resetMem_EW _ _ mh).trans hew₂ (fun _ _ h => h)
    exact (e1.trans e2 (by omega)).trans hew' (by omega)
  · have fA : MemFrame PinsA PinsC m₁ mA := by rw [← hmA]; exact frame_pins_set _ _ _
    have fh : MemFrame PinsA PinsC mA mh := by rw [← hmh]; exact frame_pins_set _ _ _
    exact (((((hf₁.mono (by simp) (by simp [PinsC])).trans fA).trans fh).trans
      (frame_pins_reset mh)).trans (hfr₂.mono (fun _ h => h) (fun x hx => by simp [PinsC, hx]))).trans hfr'

/-- **`rom_tpairs_to` in the decoder direction**: `k` type pins, each a name (`internName`), then a
reset and one expression (`internExpr`), the twin's `internTypePins` on them, their handles in the
pair slice `(o, k)`. -/
theorem tpairsTo_dec : ∀ (n : Nat) (mem : Mem) (a : AState) (q o k q' : Word) (mem' : Mem),
    SInv mem a → o.toNat + 2 * k.toNat ≤ erTop mem → romTPairsToW rom n mem q o k = some (q', mem') →
    ∃ (tps : List (ConLeche.Name × ConLeche.Expr)) (hs : List (NIdx × EIdx)) (a' : AState),
      (internTypePins tps).run a = .ok (hs, a') ∧ tps.length = k.toNat ∧ SInv mem' a' ∧
      TPinsR mem' o k hs ∧ EW o.toNat (o.toNat + 2 * k.toNat) mem mem' ∧
      MemFrame PinsA PinsC mem mem' := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ hW; simp [romTPairsToW] at hW
  | succ n ih =>
  intro mem a q o k q' mem' inv hb hW
  have htl := erTop_lt mem
  by_cases hk : k = 0
  · rw [romTPairsToW.arm1 (hc1 := hk)] at hW
    subst hk
    simp only [Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    exact ⟨[], [], a, rfl, rfl, inv, TPinsR.nil (by simpa using hb), EW.refl _ _ _, MemFrame.refl _ _ _⟩
  rw [romTPairsToW.arm2 (hc1 := hk)] at hW
  have hk1 : 1 ≤ k.toNat := by
    have : k.toNat ≠ 0 := fun h' => hk (UInt64.toNat_inj.mp (by simpa using h'))
    omega
  have hkm : (k - 1).toNat = k.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simpa using hk1)]; simp
  have ho1 : (o + 1).toNat = o.toNat + 1 := L.toNat_add_of_lt _ _ (by simp; omega)
  have ho2 : (o + 2).toNat = o.toNat + 2 := L.toNat_add_of_lt _ _ (by simp; omega)
  -- the name
  rcases hN : romNameW rom n mem q with _ | ⟨h, q₁, m₁⟩ <;> rw [hN] at hW
  · rw [romTPairsToW.k_rom_name.none] at hW; cases hW
  obtain ⟨x, rest, hd, fit, -⟩ := romNameW_dec rom hr n mem q h q₁ m₁ hN
  obtain ⟨ok1, hR1, hres1, hlt1, -, hf1⟩ :=
    romNameW_ok rom hr x fit n mem a q rest h q₁ m₁ inv.arena inv.mode hd hN
  have hrunN : (ConRon.Arena.internName x).run a = .ok (decI h, AM.st (ConRon.Arena.internName x) a) := by
    rw [← hres1]; exact AM.run_of_ok _ _ ok1
  have hstN := (ConRon.Bridge.Frontend.internName_sstep inv.ok hrunN).1
  have hfE := frame_storeE hf1
  have ht₁ := expr_top hfE
  have hs₁ : (m₁.arr64 EREC).size = (mem.arr64 EREC).size := hfE.size EREC
  have inv₁ : SInv m₁ (AM.st (ConRon.Arena.internName x) a) :=
    ⟨hR1, inv.rset.frameS hf1, hstN.ok, by rw [frame_exprA_stk hf1]; exact inv.stk,
      by rw [hf1.size CTL]; exact inv.ctl, by rw [ht₁, hs₁]; exact inv.top,
      (romNameW_topK hN).mode inv.arena.base.lit.1 inv.mode,
      flag_of_scratch inv.arena.base hR1.base hstN.scratch inv.flag, by rw [hs₁]; exact inv.cap⟩
  -- its handle
  have hT₁ := inv₁.top
  have hC₁ := inv₁.cap
  by_cases hc₀ : rclearOK (erecPutMem m₁ o h)
  case neg => rw [tpK_clear (ho := by omega) (hs := by omega) (hc := hc₀)] at hW; cases hW
  rw [tpK_some (ho := by omega) (hs := by omega) (hc := hc₀)] at hW
  rw [inv₁.lo (x := o) (by omega)] at hW hc₀
  generalize hmA : m₁.set64 EREC o h = mA at hW hc₀
  have hc : rclearOK mA := hc₀
  have htA : erTop mA = erTop m₁ := by
    rw [← hmA]; simp only [erTop]; rw [Mem.arr64_set64_ne _ _ _ _ _ (by decide)]
  have hsA : (mA.arr64 EREC).size = (m₁.arr64 EREC).size := by rw [← hmA, Mem.size_arr64_set64]
  have invA : SInv mA (AM.st (ConRon.Arena.internName x) a) :=
    inv₁.frameE (by rw [← hmA]; exact frame_set _ _ _) (by have := inv₁.top; omega)
  -- the type
  rcases hX : romExprsToW rom n (resetMem mA) q₁ (o + 1) 1 with _ | ⟨q₂, m₂⟩ <;> rw [hX] at hW
  · rw [romTPairsToW.k_rom_exprs_to.none] at hW; cases hW
  rw [romTPairsToW.k_rom_exprs_to.arm1] at hW
  obtain ⟨es₁, hs₁', mm, a₁, seen₁, hrun₁, hlen₁, inv₂, hsl₂, hew₂, hfr₂⟩ :=
    exprsTo_dec rom hr n _ _ [] ∅ q₁ (o + 1) 1 q₂ m₂ (invA.reset hc)
      (by rw [resetMem_top]; simp; omega) (by rw [resetMem_top, resetMem_size]; exact invA.top)
      (by rw [resetMem_size]; exact invA.cap) hX
  simp only [show (1 : Word).toNat = 1 from rfl, ho1] at hew₂
  obtain ⟨e, rfl⟩ : ∃ e, es₁ = [e] := by
    match es₁, hlen₁ with
    | [e], _ => exact ⟨e, rfl⟩
  have hl₂ := hsl₂.2.1
  obtain ⟨y, rfl⟩ : ∃ y, hs₁' = [y] := by
    match hs₁', hl₂ with
    | [y], _ => exact ⟨y, rfl⟩
  have hrunE := run_internExpr (run_list_one hrun₁)
  have hfm : MemFrame PinsA ExprC mA m₂ :=
    ((resetMem_frame mA).mono (fun b hb => by simp [PinsA, hb]) (fun _ h => h)).trans hfr₂
  have inv₂' : SInv m₂ a₁ := invA.of_dec inv₂ hfm (scratch_of_list invA.ok (EMemoOK.empty _) hrun₁)
  have ht₂ : erTop m₂ = erTop mA := by simp only [erTop]; rw [hfm.ctl 129 (by decide)]
  -- the rest
  obtain ⟨tps, hs, a', hrun₃, hlen, inv', htp, hew, hfr⟩ :=
    ih m₂ a₁ q₂ (o + 2) (k - 1) q' mem' inv₂' (by rw [ho2, hkm]; omega) hW
  rw [ho2, hkm] at hew
  have hsz0 := inv.top
  have h0 : rdW (mem'.arr64 EREC) o = (decI h : NIdx).word.toUInt64 := by
    rw [hew.get _ (by omega) (by omega), hew₂.get _ (by rw [resetMem_top]; omega) (by omega),
      (resetMem_EW 0 0 mA).get _ (by omega) (by omega), ← hmA, rdW_setE _ _ _ (by omega)]
    exact ((word_decI _ h hlt1).mpr rfl).symm
  have h1 : rdW (mem'.arr64 EREC) (o + 1) = y.word.toUInt64 := by
    rw [hew.get _ (by have := hew₂.top; rw [resetMem_top] at this; omega) (by omega)]
    have := hsl₂.2.2 0 (by simp)
    simpa using this
  refine ⟨(x, e) :: tps, (decI h, y) :: hs, a', run_internTypePins_cons hrunN hrunE hrun₃,
    by simp [hlen]; omega, inv', TPinsR.cons h0 h1 htp rfl (by rw [hkm]; omega)
      (by have := htp.1; have := hew.top; omega), ?_, ?_⟩
  · have eA : EW o.toNat (o.toNat + 1) m₁ mA := by rw [← hmA]; exact EW.set m₁ o h
    exact (((((EW.expr o.toNat (o.toNat + 2 * k.toNat) hfE).trans eA (by omega)).trans
      (resetMem_EW (o.toNat + 1) (o.toNat + 2) mA) (by omega)).trans hew₂ (by omega)).trans hew
      (by omega))
  · exact (((frame_pins_expr hfE).trans (by rw [← hmA]; exact frame_pins_set _ _ _)).trans
      ((frame_pins_reset mA).trans (hfr₂.mono (fun _ h => h) (fun x hx => by simp [PinsC, hx])))).trans hfr

/-- **`rom_tpins_to` in the decoder direction**: type-pin lists `j ‥ 7`, each a fresh pair slice and
the twin's `internTypePins`; list `j + i`'s header at `r + 24 + 2 (j + i)`, its slice above the
old top. -/
theorem tpinsTo_dec : ∀ (n : Nat) (mem : Mem) (a : AState) (q r j q' : Word) (mem' : Mem),
    SInv mem a → j.toNat ≤ 8 → r.toNat + 40 ≤ erTop mem →
    romTPinsToW rom n mem q r j = some (q', mem') →
    ∃ (tss : List (List (ConLeche.Name × ConLeche.Expr))) (hts : List (List (NIdx × EIdx))) (a' : AState),
      (tss.mapM internTypePins).run a = .ok (hts, a') ∧ tss.length = 8 - j.toNat ∧
      hts.length = 8 - j.toNat ∧ SInv mem' a' ∧
      (∀ i (hi : i < hts.length), THdrR mem' r (j.toNat + i) hts[i] ∧
        erTop mem ≤ (rdW (mem'.arr64 EREC) (r + 24 + 2 * UInt64.ofNat (j.toNat + i))).toNat) ∧
      EW (r.toNat + 24 + 2 * j.toNat) (r.toNat + 40) mem mem' ∧ MemFrame PinsA PinsC mem mem' := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ hW; simp [romTPinsToW] at hW
  | succ n ih =>
  intro mem a q r j q' mem' inv hj hb hW
  have htl := erTop_lt mem
  by_cases h8 : j = 8
  · rw [romTPinsToW.arm1 (hc1 := h8)] at hW
    subst h8
    simp only [Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    exact ⟨[], [], a, rfl, by simp, by simp, inv, fun i hi => by simp at hi, EW.refl _ _ _,
      MemFrame.refl _ _ _⟩
  by_cases hu' : u64OK rom q
  case neg => rw [romTPinsToW.abort1 (hc1 := h8) (hc2 := by simpa using hu')] at hW; cases hW
  by_cases hbig : 4294967296 ≤ u64W rom q
  · rw [romTPinsToW.abort2 (hc1 := h8) (hc2 := decide_eq_true hu') (hc3 := hbig)] at hW; cases hW
  rw [romTPinsToW_step (hj := h8) (hb := hu') (hl := hbig)] at hW
  have hj8 : j.toNat < 8 := by
    have : j.toNat ≠ 8 := fun h' => h8 (UInt64.toNat_inj.mp (by simpa using h'))
    omega
  generalize hl : u64W rom q = l at hW hbig
  have hlt : l.toNat < 4294967296 := by
    have : ¬ (4294967296 : Word).toNat ≤ l.toNat := fun h' => hbig (UInt64.le_iff_toNat_le.mpr h')
    simpa using this
  have h2l : (2 * l).toNat = 2 * l.toNat := by
    rw [UInt64.toNat_mul]; simp only [UInt64.reduceToNat]; omega
  rcases hA : erAllocW mem (2 * l) with _ | ⟨o, m₁⟩ <;> rw [hA] at hW
  · rw [romTPinsToW.k_erec_alloc.none] at hW; cases hW
  obtain ⟨ho, ht₁, hroom, hf₁, hew₁⟩ := erAlloc_ok hA inv.ctl inv.flag
  rw [h2l] at ht₁ hroom
  obtain ⟨hi8, hi9⟩ := thdrIdx (r := r) (j := j) (by omega) hj8
  have hs₁ : (m₁.arr64 EREC).size = (mem.arr64 EREC).size := hf₁.size EREC
  have inv₁ : SInv m₁ a := inv.frameE (hf₁.mono (by simp) (by simp)) (by omega)
  -- the header
  generalize hmA : m₁.set64 EREC (r + 24 + 2 * j) o = mA
  generalize hmh : mA.set64 EREC (r + 25 + 2 * j) l = mh
  have hlh : tpinsHdr m₁ r j o l = mh := by
    rw [← hmh, ← hmA, tpinsHdr, inv₁.lo (x := r + 24 + 2 * j) (by omega), inv₁.lo (x := r + 25 + 2 * j) (by omega)]
  have hcA : mA.arr64 CTL = m₁.arr64 CTL := by rw [← hmA, Mem.arr64_set64_ne _ _ _ _ _ (by decide)]
  have hch : mh.arr64 CTL = mA.arr64 CTL := by rw [← hmh, Mem.arr64_set64_ne _ _ _ _ _ (by decide)]
  have hsA : (mA.arr64 EREC).size = (m₁.arr64 EREC).size := by rw [← hmA, Mem.size_arr64_set64]
  have hsh : (mh.arr64 EREC).size = (mA.arr64 EREC).size := by rw [← hmh, Mem.size_arr64_set64]
  have htA : erTop mA = erTop m₁ := by simp only [erTop, hcA]
  have hth : erTop mh = erTop mA := by simp only [erTop, hch]
  have invA : SInv mA a := inv₁.frameE (by rw [← hmA]; exact frame_set _ _ _) (by omega)
  have invh : SInv mh a := invA.frameE (by rw [← hmh]; exact frame_set _ _ _) (by omega)
  have ewA : EW (r.toNat + 24 + 2 * j.toNat) (r.toNat + 24 + 2 * j.toNat + 1) m₁ mA := by
    rw [← hmA, ← hi8]; exact EW.set _ _ _
  have ewh : EW (r.toNat + 25 + 2 * j.toNat) (r.toNat + 25 + 2 * j.toNat + 1) mA mh := by
    rw [← hmh, ← hi9]; exact EW.set _ _ _
  have hT := inv.top
  have hC := inv.cap
  rw [tpinsK_some (h8 := by omega) (h8s := by omega) (h9 := by omega) (h9s := by omega), hlh] at hW
  rcases hX : romTPairsToW rom n mh (q + 8) o l with _ | ⟨q₁, m₂⟩ <;> rw [hX] at hW
  · rw [romTPinsToW.k_rom_tpairs_to.none] at hW; cases hW
  rw [romTPinsToW.k_rom_tpairs_to.arm1] at hW
  obtain ⟨tps, hs, a₁, hrun₁, hlen₁, inv₂, htp₂, hew₂, hfr₂⟩ :=
    tpairsTo_dec rom hr n mh a (q + 8) o l q₁ m₂ invh (by omega) hX
  have ht₂ := hew₂.top
  obtain ⟨tss, hts, a', hrun₂, hl1, hl2, inv', hall, hew', hfr'⟩ :=
    ih m₂ a₁ q₁ r (j + 1) q' mem' inv₂ (by rw [succN hj8]; omega) (by omega) hW
  rw [succN hj8] at hl1 hl2 hew'
  -- the header words, kept to the end
  have hkeep : ∀ x : Word, x.toNat < erTop mh → x.toNat < o.toNat →
      x.toNat < r.toNat + 24 + 2 * (j.toNat + 1) → rdW (mem'.arr64 EREC) x = rdW (mh.arr64 EREC) x := by
    intro x hx hxo hxr
    rw [hew'.get _ (by have := hew₂.top; omega) (by omega), hew₂.get _ hx (by omega)]
  have hv8 : rdW (mem'.arr64 EREC) (r + 24 + 2 * j) = o := by
    rw [hkeep _ (by omega) (by omega) (by omega), ← hmh, rdW_set64, ite_eq_right (by
      intro ⟨_, h', _⟩; have := congrArg UInt64.toNat h'; omega), ← hmA, rdW_setE _ _ _ (by omega)]
  have hv9 : rdW (mem'.arr64 EREC) (r + 25 + 2 * j) = l := by
    rw [hkeep _ (by omega) (by omega) (by omega), ← hmh, rdW_setE _ _ _ (by omega)]
  have htp' : TPinsR mem' o l hs := htp₂.frame hew' (by omega)
  refine ⟨tps :: tss, hs :: hts, a', run_mapM_cons hrun₁ hrun₂, by simp; omega,
    by simp; omega, inv', fun i hi => ?_, ?_, ?_⟩
  · cases i with
    | zero =>
      simp only [THdrR, Nat.add_zero, UInt64.ofNat_toNat, List.getElem_cons_zero, hv8, hv9]
      exact ⟨htp', by omega⟩
    | succ i =>
      have := hall i (by simpa using hi)
      rw [succN hj8, show j.toNat + 1 + i = j.toNat + (i + 1) by omega] at this
      simp only [List.getElem_cons_succ]
      exact ⟨this.1, by have := hew₂.top; omega⟩
  · have e1 := ((hew₁ (r.toNat + 24 + 2 * j.toNat) (r.toNat + 40)).trans ewA (by omega)).trans ewh
      (by omega)
    exact (e1.trans hew₂ (by omega)).trans hew' (by omega)
  · have fA : MemFrame PinsA PinsC m₁ mA := by rw [← hmA]; exact frame_pins_set _ _ _
    have fh : MemFrame PinsA PinsC mA mh := by rw [← hmh]; exact frame_pins_set _ _ _
    exact ((((hf₁.mono (by simp) (by simp [PinsC])).trans fA).trans fh).trans hfr₂).trans hfr'

/-- **`rom_sets_to` in the decoder direction**: `k` variants, the twin's `internPinSets` on them,
record `i`'s pointer at `o + i`, every record above the old top. -/
theorem setsTo_dec : ∀ (n : Nat) (mem : Mem) (a : AState) (q o k q' : Word) (mem' : Mem),
    SInv mem a → o.toNat + k.toNat ≤ erTop mem → romSetsToW rom n mem q o k = some (q', mem') →
    ∃ (pins : List ConLeche.NatOpPinSet) (ips : List INatOpPinSet) (a' : AState),
      (internPinSets pins).run a = .ok (ips, a') ∧ ips.length = k.toNat ∧ SInv mem' a' ∧
      (∀ i (hi : i < ips.length), PinSetR mem' (rdW (mem'.arr64 EREC) (o + UInt64.ofNat i)) ips[i] ∧
        LowB (erTop mem) mem' (rdW (mem'.arr64 EREC) (o + UInt64.ofNat i))) ∧
      EW o.toNat (o.toNat + k.toNat) mem mem' ∧ MemFrame PinsA PinsC mem mem' := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ hW; simp [romSetsToW] at hW
  | succ n ih =>
  intro mem a q o k q' mem' inv hb hW
  have htl := erTop_lt mem
  by_cases hk : k = 0
  · rw [romSetsToW.arm1 (hc1 := hk)] at hW
    subst hk
    simp only [Option.some.injEq, Prod.mk.injEq] at hW
    obtain ⟨rfl, rfl⟩ := hW
    exact ⟨[], [], a, rfl, by simp, inv, fun i hi => by simp at hi, EW.refl _ _ _, MemFrame.refl _ _ _⟩
  rw [romSetsToW.arm2 (hc1 := hk)] at hW
  have hk1 : 1 ≤ k.toNat := by
    have : k.toNat ≠ 0 := fun h' => hk (UInt64.toNat_inj.mp (by simpa using h'))
    omega
  have hkm : (k - 1).toNat = k.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; simpa using hk1)]; simp
  have ho1 : (o + 1).toNat = o.toNat + 1 := L.toNat_add_of_lt _ _ (by simp; omega)
  rcases hA : erAllocW mem 54 with _ | ⟨r, m₁⟩ <;> rw [hA] at hW
  · rw [romSetsToW.k_erec_alloc.none] at hW; cases hW
  rw [romSetsToW.k_erec_alloc.arm1] at hW
  obtain ⟨hr₀, ht₁, hroom, hf₁, hew₁⟩ := erAlloc_ok hA inv.ctl inv.flag
  have hs₁ : (m₁.arr64 EREC).size = (mem.arr64 EREC).size := hf₁.size EREC
  have h24 : (54 : Word).toNat = 54 := rfl
  have inv₁ : SInv m₁ a := inv.frameE (hf₁.mono (by simp) (by simp)) (by omega)
  have htl₀ := erTop_lt m₁
  have r34 : (r + 34).toNat = r.toNat + 34 := L.toNat_add_of_lt _ _ (by simp; omega)
  have r24 : (r + 24).toNat = r.toNat + 24 := L.toNat_add_of_lt _ _ (by simp; omega)
  have r14 : (r + 14).toNat = r.toNat + 14 := L.toNat_add_of_lt _ _ (by simp; omega)
  -- the eight pins
  rcases hP : romPinsToW rom n m₁ q r 0 with _ | ⟨q₁, m₂⟩ <;> rw [hP] at hW
  · rw [romSetsToW.k_rom_pins_to.none] at hW; cases hW
  rw [romSetsToW.k_rom_pins_to.arm1] at hW
  obtain ⟨es, hs, a₁, hrunP, hlenE, inv₂, hslP, ewP, frP⟩ :=
    pinsTo_dec rom hr n m₁ a q r 0 q₁ m₂ inv₁ (by decide) (by omega) hP
  -- the eight lists
  rcases hL : romListsToW rom n m₂ q₁ r 0 with _ | ⟨q₂, m₃₀⟩ <;> rw [hL] at hW
  · rw [romSetsToW.k_rom_lists_to.none] at hW; cases hW
  rw [romSetsToW.k_rom_lists_to.arm1] at hW
  obtain ⟨ess, hss, a₂, hrunL, hl1, hl2, inv₃₀, hallL, ewL, frL⟩ :=
    listsTo_dec rom hr n m₂ a₁ q₁ r 0 q₂ m₃₀ inv₂ (by decide) (by have := ewP.top; omega) hL
  -- the literal pins: pins `6‥7` of base `r + 34`
  rcases hP2 : romPinsToW rom n m₃₀ q₂ (r + 34) 6 with _ | ⟨q₂', m₄⟩ <;> rw [hP2] at hW
  · rw [romSetsToW.k_rom_pins_to_2.none] at hW; cases hW
  rw [romSetsToW.k_rom_pins_to_2.arm1] at hW
  obtain ⟨les, lhs, a₂', hrunP2, hlenE2, inv₄, hslP2, ewP2, frP2⟩ :=
    pinsTo_dec rom hr n m₃₀ a₂ q₂ (r + 34) 6 q₂' m₄ inv₃₀ (by decide)
      (by have := ewP.top; have := ewL.top; omega) hP2
  -- the literal lists: lists `5‥7` of base `r + 24`
  rcases hL2 : romListsToW rom n m₄ q₂' (r + 24) 5 with _ | ⟨q₂'', m₅⟩ <;> rw [hL2] at hW
  · rw [romSetsToW.k_rom_lists_to_2.none] at hW; cases hW
  rw [romSetsToW.k_rom_lists_to_2.arm1] at hW
  obtain ⟨less, lhss, a₂'', hrunL2, hll1, hll2, inv₅, hallL2, ewL2, frL2⟩ :=
    listsTo_dec rom hr n m₄ a₂' q₂' (r + 24) 5 q₂'' m₅ inv₄ (by decide)
      (by have := ewP.top; have := ewL.top; have := ewP2.top; omega) hL2
  -- the eight type-pin lists
  rcases hT : romTPinsToW rom n m₅ q₂'' r 0 with _ | ⟨q₃₀, m₆⟩ <;> rw [hT] at hW
  · rw [romSetsToW.k_rom_tpins_to.none] at hW; cases hW
  rw [romSetsToW.k_rom_tpins_to.arm1] at hW
  obtain ⟨tss, hts, a₃₀, hrunT, ht1, ht2, inv₆, hallT, ewT, frT⟩ :=
    tpinsTo_dec rom hr n m₅ a₂'' q₂'' r 0 q₃₀ m₆ inv₅ (by decide)
      (by have := ewP.top; have := ewL.top; have := ewP2.top; have := ewL2.top; omega) hT
  -- the literal type-pin lists: lists `5‥7` of base `r + 14`
  rcases hT2 : romTPinsToW rom n m₆ q₃₀ (r + 14) 5 with _ | ⟨q₃, m₃⟩ <;> rw [hT2] at hW
  · rw [romSetsToW.k_rom_tpins_to_2.none] at hW; cases hW
  obtain ⟨ltss, lhts, a₃, hrunT2, hlt1, hlt2, inv₃, hallT2, ewT2, frT2⟩ :=
    tpinsTo_dec rom hr n m₆ a₃₀ q₃₀ (r + 14) 5 q₃ m₃ inv₆ (by decide)
      (by have := ewP.top; have := ewL.top; have := ewP2.top; have := ewL2.top; have := ewT.top; omega) hT2
  simp only [UInt64.add_zero, show (8 : Word) - 0 = 8 from rfl, show (0 : Word).toNat = 0 from rfl,
    Nat.add_zero, Nat.mul_zero, Nat.sub_zero, Nat.zero_add] at hslP ewP hlenE hl1 hl2 ewL hallL
  simp only [show (0 : Word).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero, Nat.sub_zero,
    Nat.zero_add] at ht1 ht2 ewT hallT
  simp only [show (6 : Word).toNat = 6 from rfl, show (8 : Word) - 6 = 2 from rfl, r34] at hslP2 ewP2 hlenE2
  simp only [show (5 : Word).toNat = 5 from rfl, r24, r14] at hll1 hll2 ewL2 hallL2 hlt1 hlt2 ewT2 hallT2
  rw [show r + 34 + 6 = r + 40 by rw [UInt64.add_assoc]; rfl] at hslP2
  have hh8 : hs.length = 8 := hslP.2.1.symm
  have hh2 : lhs.length = 2 := hslP2.2.1.symm
  obtain ⟨ps, ip, hrunV, hpins, hcerts, htpins, hlpins, hlcerts, hltpins⟩ :=
    run_internPinSet hlenE hl1 hlenE2 hll1 ht1 hlt1 hh8 hl2 hh2 hll2 ht2 hlt2 hrunP hrunL hrunP2
      hrunL2 hrunT hrunT2
  have htop₂ := ewP.top
  have htop₃₀ := ewL.top
  have htop₄ := ewP2.top
  have htop₅ := ewL2.top
  have htop₆ := ewT.top
  have htop₃ := ewT2.top
  have hrec : PinSetR m₃ r ip ∧ LowB (erTop mem) m₃ r := by
    have htl₁ := erTop_lt m₁
    have hrm : r.toNat = erTop mem := hr₀
    have ht54 : erTop m₁ = r.toNat + 54 := by rw [ht₁]; rfl
    -- the eight lists' headers, through the four later steps
    have hL8 : ∀ j (hj : j < 8), HdrR m₃ r j ((certsOf ip)[j]'(by rw [certsOf_length]; exact hj)) ∧
        HdrLow (erTop mem) m₃ r j := by
      intro j hj
      obtain ⟨h0, hlo⟩ := hallL j (by rw [hl2]; exact hj)
      have e : hss[j]'(by rw [hl2]; exact hj) = (certsOf ip)[j]'(by rw [certsOf_length]; exact hj) := by
        simp only [hcerts]
      rw [e] at h0
      obtain ⟨k1, e1⟩ := h0.frameAt hj (by omega) (.inl (by omega)) (by omega) ewP2
      obtain ⟨k2, e2⟩ := k1.frameAt hj (by omega) (.inl (by omega)) (by rw [e1]; omega) ewL2
      obtain ⟨k3, e3⟩ := k2.frameAt hj (by omega) (.inl (by omega)) (by rw [e2, e1]; omega) ewT
      obtain ⟨k4, e4⟩ := k3.frameAt hj (by omega) (.inl (by omega)) (by rw [e3, e2, e1]; omega) ewT2
      exact ⟨k4, by unfold HdrLow; rw [e4, e3, e2, e1]; omega⟩
    -- the eight type-pin lists' headers, through the last step
    have hT8 : ∀ j (hj : j < 8), THdrR m₃ r j ((tpinsOf ip)[j]'(by rw [tpinsOf_length]; exact hj)) ∧
        THdrLow (erTop mem) m₃ r j := by
      intro j hj
      obtain ⟨h0, hlo⟩ := hallT j (by rw [ht2]; exact hj)
      have e : hts[j]'(by rw [ht2]; exact hj) = (tpinsOf ip)[j]'(by rw [tpinsOf_length]; exact hj) := by
        simp only [htpins]
      rw [e] at h0
      obtain ⟨k4, e4⟩ := h0.frameAt hj (by omega) (.inl (by omega)) (by omega) ewT2
      exact ⟨k4, by unfold THdrLow; rw [e4]; omega⟩
    -- the literal lists' headers, through the two later steps
    have hL3 : ∀ j (hj : j < 3),
        HdrR m₃ (r + 24) (5 + j) ((litCertsOf ip)[j]'(by rw [litCertsOf_length]; exact hj)) ∧
        HdrLow (erTop mem) m₃ (r + 24) (5 + j) := by
      intro j hj
      obtain ⟨h0, hlo⟩ := hallL2 j (by rw [hll2]; exact hj)
      have e : lhss[j]'(by rw [hll2]; exact hj) =
          (litCertsOf ip)[j]'(by rw [litCertsOf_length]; exact hj) := by
        simp only [hlcerts]
      rw [e] at h0
      obtain ⟨k3, e3⟩ := h0.frameAt (by omega) (by omega) (.inr (by omega)) (by omega) ewT
      obtain ⟨k4, e4⟩ := k3.frameAt (by omega) (by omega) (.inl (by omega)) (by rw [e3]; omega) ewT2
      exact ⟨k4, by unfold HdrLow; rw [e4, e3]; omega⟩
    -- the literal type-pin lists' headers
    have hT3 : ∀ j (hj : j < 3),
        THdrR m₃ (r + 14) (5 + j) ((litTpinsOf ip)[j]'(by rw [litTpinsOf_length]; exact hj)) ∧
        THdrLow (erTop mem) m₃ (r + 14) (5 + j) := by
      intro j hj
      obtain ⟨h0, hlo⟩ := hallT2 j (by rw [hlt2]; exact hj)
      have e : lhts[j]'(by rw [hlt2]; exact hj) =
          (litTpinsOf ip)[j]'(by rw [litTpinsOf_length]; exact hj) := by
        simp only [hltpins]
      rw [e] at h0
      exact ⟨h0, by unfold THdrLow; omega⟩
    refine ⟨⟨by omega, ?_, fun j hj => (hL8 j hj).1, fun j hj => (hT8 j hj).1, ⟨?_,
        fun j hj => (hL3 j hj).1, fun j hj => (hT3 j hj).1⟩⟩,
      by omega, fun j hj => (hL8 j hj).2, fun j hj => (hT8 j hj).2, fun j hj => (hL3 j hj).2,
      fun j hj => (hT3 j hj).2⟩
    · rw [hpins]
      exact ((((hslP.frame ewL (by simp <;> omega)).frame ewP2 (by simp <;> omega)).frame ewL2
        (by simp <;> omega)).frame ewT (by simp <;> omega)).frame ewT2 (by simp <;> omega)
    · rw [hlpins]
      have h40 : (r + 40).toNat = r.toNat + 40 := L.toNat_add_of_lt _ _ (by simp <;> omega)
      exact ((hslP2.frame ewL2 (by simp [h40] <;> omega)).frame ewT (by simp [h40] <;> omega)).frame ewT2
        (by simp [h40] <;> omega)
  rw [sets4K_some (ho := by have := inv₃.top; have := inv₃.cap; omega) (hs := by have := inv₃.top; omega),
    inv₃.lo (x := o) (by omega)] at hW
  generalize hm₄ : m₃.set64 EREC o r = m₄ at hW
  have hs₃ : (m₃.arr64 EREC).size = (mem.arr64 EREC).size := by
    rw [ewT2.size, ewT.size, ewL2.size, ewP2.size, ewL.size, ewP.size, hs₁]
  have hc₄ : m₄.arr64 CTL = m₃.arr64 CTL := by rw [← hm₄, Mem.arr64_set64_ne _ _ _ _ _ (by decide)]
  have ht₄ : erTop m₄ = erTop m₃ := by simp only [erTop, hc₄]
  have hsz₄ : (m₄.arr64 EREC).size = (m₃.arr64 EREC).size := by rw [← hm₄, Mem.size_arr64_set64]
  have inv₄ : SInv m₄ a₃ := inv₃.frameE (by rw [← hm₄]; exact frame_set _ _ _) (by have := inv₃.top; omega)
  have ew₄ : EW o.toNat (o.toNat + 1) m₃ m₄ := by rw [← hm₄]; exact EW.set _ _ _
  obtain ⟨pins, ips, a', hrunS, hlen', inv', hall', ew', fr'⟩ :=
    ih m₄ a₃ q₃ (o + 1) (k - 1) q' mem' inv₄ (by omega) hW
  rw [ho1, hkm] at ew'
  have hslot : rdW (mem'.arr64 EREC) (o + UInt64.ofNat 0) = r := by
    simp only [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
    rw [ew'.get _ (by omega) (by omega), ← hm₄, rdW_setE _ _ _ (by omega)]
  refine ⟨ps :: pins, ip :: ips, a', run_internPinSets_cons hrunV hrunS, by simp; omega, inv',
    fun i hi => ?_, ?_, ?_⟩
  · cases i with
    | zero =>
      rw [hslot]
      have h1 := hrec.1.frame hrec.2 ew₄ (by omega)
      exact h1.1.frame h1.2 ew' (by omega)
    | succ i =>
      have := hall' i (by simpa using hi)
      rw [show o + 1 + UInt64.ofNat i = o + UInt64.ofNat (i + 1) by
        rw [UInt64.ofNat_add, UInt64.ofNat_one]; ac_rfl] at this
      exact ⟨this.1, this.2.mono (by omega)⟩
  · have w1 := (((hew₁ o.toNat (o.toNat + k.toNat)).trans ewP (by omega)).trans ewL (by omega)).trans
      ewP2 (by omega)
    have w2 := ((w1.trans ewL2 (by omega)).trans ewT (by omega)).trans ewT2 (by omega)
    exact (w2.trans ew₄ (by omega)).trans ew' (by omega)
  · have f₄ : MemFrame PinsA PinsC m₃ m₄ := by rw [← hm₄]; exact frame_pins_set _ _ _
    exact ((((((((hf₁.mono (by simp) (by simp [PinsC])).trans frP).trans frL).trans frP2).trans frL2).trans
      frT).trans frT2).trans f₄).trans fr'

end dec

/-! ## `intern_pin_sets` -/

/-- **`intern_pin_sets` refines `internPinSets` in the decoder direction**: a model run that
returns read some variant list `pins`; the twin's `internPinSets pins` succeeds, and the records
are in `EREC` as `PinSetsR` says. Every write is to fresh records (`ErecGrow`), in the stage's
frame. -/
theorem internPinSetsW_dec (rom : List UInt8) (hr : RomOK rom) (n : Nat) (mem : Mem) (a : AState)
    (q q' : Word) (mem' : Mem) (hA : ArenaD mem a) (hmo : ModeOK mem) (hR : RsetR mem) (hok : StateOK a)
    (hstk : (stkTop mem).toNat < 2 ^ 61) (hc : 151 < (mem.arr64 CTL).size)
    (hfl : rdW (mem.arr64 CTL) 1 = 0) (hcap : (mem.arr64 EREC).size < 2 ^ 40)
    (hW : internPinSetsW rom n mem q = some (q', mem')) :
    ∃ (pins : List ConLeche.NatOpPinSet) (ips : List INatOpPinSet) (a' : AState),
      (internPinSets pins).run a = .ok (ips, a') ∧ ArenaD mem' a' ∧ PinSetsR mem' ips ∧ StateOK a' ∧
      RsetR mem' ∧ (stkTop mem').toNat < 2 ^ 61 ∧ ErecGrow mem mem' ∧ MemFrame PinsA PinsC mem mem' ∧
      erTop mem' ≤ (mem'.arr64 EREC).size ∧ ModeOK mem' := by
  cases n with
  | zero => simp [internPinSetsW] at hW
  | succ n =>
  by_cases hu : u64OK rom q
  case neg => rw [internPinSetsW.abort1 (hc1 := by simpa using hu)] at hW; cases hW
  rw [internPinSetsW_eq rom n mem q hu] at hW
  generalize hcw : u64W rom q = c at hW
  rcases hAl : erAllocW mem c with _ | ⟨o, m₁⟩ <;> rw [hAl] at hW
  · rw [internPinSetsW.k_erec_alloc.none] at hW; cases hW
  rw [internPinSetsW.k_erec_alloc.arm1] at hW
  obtain ⟨ho, ht₁, hroom, hf₁, -⟩ := erAlloc_ok hAl hc hfl
  generalize hm₂ : (m₁.set64 CTL 150 o).set64 CTL 151 c = m₂ at hW
  have hf₂ : MemFrame [EREC] [129, 150, 151] mem m₂ := by
    rw [← hm₂]
    exact ((hf₁.mono (by simp) (by simp)).trans ((MemFrame.setCtl _ 150 o).mono (by simp) (by simp))).trans
      ((MemFrame.setCtl _ 151 c).mono (by simp) (by simp))
  have hc₁ : 151 < (m₁.arr64 CTL).size := by rw [hf₁.size CTL]; exact hc
  have hE₂ : m₂.arr64 EREC = mem.arr64 EREC := by
    rw [← hm₂, Mem.arr64_set64_ne _ _ _ _ _ (by decide), Mem.arr64_set64_ne _ _ _ _ _ (by decide)]
    exact hf₁.1 EREC (by simp) (by decide)
  have h150' : 150 < (m₁.arr64 CTL).size := by omega
  have h129 : rdW (m₂.arr64 CTL) 129 = rdW (m₁.arr64 CTL) 129 := by
    rw [← hm₂]; simp [rdW_set64]
  have h150 : rdW (m₂.arr64 CTL) 150 = o := by
    rw [← hm₂]; simp [rdW_set64, h150']
  have h151 : rdW (m₂.arr64 CTL) 151 = c := by
    rw [← hm₂]; simp [rdW_set64, Mem.size_arr64_set64]; intro h; omega
  have ht₂ : erTop m₂ = erTop m₁ := by simp only [erTop, h129]
  have inv₂ : SInv m₂ a := ⟨L.Arena.ArenaD.frameHi hf₂ hiA hiC hA,
    hR.frame hf₂ (by decide) (by decide) (by decide) (by decide), hok,
    by simp only [stkTop]; rw [hf₂.ctl 131 (by decide)]; exact hstk,
    by rw [hf₂.size CTL]; exact hc, by rw [ht₂, ht₁, hE₂]; exact hroom, hmo.frame hf₂ (by decide) (by decide),
    by rw [hf₂.ctl 1 (by decide)]; exact hfl, by rw [hE₂]; exact hcap⟩
  obtain ⟨pins, ips, a', hrun, hlen, inv', hall, ew, fr⟩ :=
    setsTo_dec rom hr n m₂ a (q + 8) o c q' mem' inv₂ (by omega) hW
  have hfr : MemFrame PinsA PinsC mem mem' := (hf₂.mono (by simp [PinsA]) (by simp [PinsC])).trans fr
  refine ⟨pins, ips, a', hrun, inv'.arena, ⟨by rw [ew.c151, h151, hlen], by
    rw [ew.c150, h150]; have := ew.top; omega, fun k hk => by rw [ew.c150, h150]; exact (hall k hk).1⟩,
    inv'.ok, inv'.rset, inv'.stk, ⟨by have := ew.top; omega, fun i hi => ?_, ?_, fun i _ => ?_⟩,
    hfr, inv'.top, inv'.mode⟩
  · rw [ew.low i (by omega) (by omega), hE₂]
  · simp only [erecTop1]; rw [hfr.ctl 130 (by decide)]; exact Nat.le_refl _
  · rw [hfr.arr (tier1 EREC) (by decide) (by decide)]

end L.Rom
