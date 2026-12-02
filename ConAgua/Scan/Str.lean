module

meta import ConAgua.L.Semantics
meta import ConAgua.L.Examples
meta import ConAgua.Scan.Leaves
meta import ConAgua.Scan.Utf8
public import ConAgua.L.Examples
public import ConAgua.Scan.Leaves
public import ConAgua.Scan.Utf8
import ConAgua.Census.Attr
import ConAgua.Front.Preserve
import ConAgua.L.Blocks
import ConAgua.L.GrindAttr
public import ConAgua.Scan.Common
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import Std.WP.Tactic
import Std.WP.Triple.SpecLemmas

@[expose] public section

/-!
# `scan_string` (`scan_fast.rs:1087`), validating only

Rust's `scan_string(b, i)` returns the string's code points; the validator returns only the
position after the closing quote, or `0`. The parts:

* `utf8_valid(k, n)`: `1` if `[k, n)` is valid UTF-8, else `0`. It is Rust's `utf8_decode`
  without the output vector: the same loop over `utf8_char` (`ConAgua.Scan.Utf8`).
* `byte_in(k, e)`, `hex_val(c)`, `hex4(j, e)`: Rust's `byte_at` (on the string body, which ends
  at `e`: con-leche hands `unescapeGo` the body sliced out), `hex_val`, `hex4`; an `Option<u32>`
  is the two words `(ok, value)`.
* `unescape(j, e)`: `1` if the body `[j, e)` with escapes is a string, else `0`. con-leche's
  `unescapeGo` decodes each maximal run of raw bytes up to the next backslash with
  `String.fromUTF8?` and each escape on its own: a short escape, a `\u` escape of a scalar value,
  or a high surrogate `\u` escape followed by a `\u` escape of a low one; anything else (a lone
  or reversed surrogate, a bad escape, bytes that are not UTF-8) is an error. The validator
  stores nothing: it checks each escape as con-leche does (`u_next`) and validates each raw run
  when it reaches its end (`utf8_valid(r, j)`, `r` the start of the run;
  `ConAgua.Scan.StrLink`).
* `scan_string(i)`.

The models compute with words, as the L code does.
-/

set_option experimental.vcgen true

open Std.WP
open scoped Lean.Order

namespace L.Scan.Str

open L.Scan.Utf8 (byteW utf8CharN)

attribute [local lang_grind] badUtf8W badSurW
open L.Scan.Leaves (hasEscapeN)
open L.Examples (strCloseN)

/-! ## `utf8_valid` -/

def utf8ValidLoop : Stmt := lblk (k, n, cp, l) {
  while k < n {
    k := scan!(IN.u8, k, n, hiC);
    if k < n {
      (cp, l) := call utf8_char(k, n);
      if l == 0 { return 0 };
      k += l
    }
  }
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:657-677 ConLeche.Frontend.scanString -/
@[no_expose] def utf8Valid : FunDecl := lfn (k, n) locals (cp, l) {
  ⟪utf8ValidLoop⟫;
  return 1
}

/-- `1` if the bytes `[k, n)` are valid UTF-8, else `0`: `utf8LoopN` without the output. -/
def utf8ValidN (b : Array UInt8) (k n : Word) : Word :=
  if k < n then
    if (utf8CharN b k n).2 = 0 then 0
    else if k < k + (utf8CharN b k n).2 then utf8ValidN b (k + (utf8CharN b k n).2) n
    else 0
  else 1
termination_by n.toNat - k.toNat
decreasing_by
  rename_i h1 _ h2
  rw [UInt64.lt_iff_toNat_lt] at h1 h2
  omega

section
variable (b : Array UInt8) (k n : Word)

/-! One guarded equation per arm (DESIGN.md, "Proof recipe"), as for `utf8LoopN`. -/

theorem utf8ValidN_end (h : ¬ k < n) : utf8ValidN b k n = 1 := by rw [utf8ValidN]; simp [h]
theorem utf8ValidN_bad (h : k < n) (h0 : (utf8CharN b k n).2 = 0) : utf8ValidN b k n = 0 := by
  rw [utf8ValidN]; simp [h, h0]
theorem utf8ValidN_step (k' : Word) (h : k < n) (h0 : (utf8CharN b k n).2 ≠ 0)
    (hw : k < k + (utf8CharN b k n).2) (hk' : k' = k + (utf8CharN b k n).2) :
    utf8ValidN b k n = utf8ValidN b k' n := by
  subst hk'; rw [utf8ValidN]; simp [h, h0, hw]
theorem utf8ValidN_wrap (h : k < n) (h0 : (utf8CharN b k n).2 ≠ 0)
    (hw : ¬ k < k + (utf8CharN b k n).2) : utf8ValidN b k n = 0 := by
  rw [utf8ValidN]; simp [h, h0, hw]

grind_pattern [lang_grind] utf8ValidN_end => utf8ValidN b k n
grind_pattern [lang_grind] utf8ValidN_bad => utf8ValidN b k n, utf8CharN b k n
grind_pattern [lang_grind] utf8ValidN_step => utf8ValidN b k n, utf8CharN b k n, utf8ValidN b k' n
grind_pattern [lang_grind] utf8ValidN_wrap => utf8ValidN b k n, utf8CharN b k n

/-- The validator answers `0` or `1`. -/
theorem utf8ValidN_01 : utf8ValidN b k n = 0 ∨ utf8ValidN b k n = 1 := by
  fun_induction utf8ValidN b k n <;> simp_all

end

/-- Every byte before the scan's result is outside the class. -/
theorem scanN_before (b : Array UInt8) (c : List UInt8) (e : Nat) :
    ∀ i x, i ≤ x → x < scanN b c i e → c[(b[x]!).toNat]! = 0 := by
  intro i
  induction i using scanN.induct b c e with
  | case1 i hi hc => intro x h1 h2; rw [scanN_hit b c i e hi hc] at h2; omega
  | case2 i hi hc ih =>
    intro x h1 h2
    rw [scanN_miss b c i e hi (by simpa using hc)] at h2
    by_cases hx : x = i
    · subst hx; simpa using hc
    · exact ih x (by omega) h2
  | case3 i hi => intro x h1 h2; rw [scanN_end b c i e hi] at h2; omega

/-- Validity skips a run of ASCII bytes. -/
theorem utf8ValidN_skip (b : Array UInt8) : ∀ d (k k' n : Word), k'.toNat - k.toNat = d → k ≤ k' → k' ≤ n →
    (∀ x, k.toNat ≤ x → x < k'.toNat → x < b.size → b[x]! < 128) → utf8ValidN b k n = utf8ValidN b k' n := by
  intro d
  induction d with
  | zero =>
    intro k k' n hd h1 h2 _
    have : k = k' :=
      UInt64.le_antisymm h1 (UInt64.le_iff_toNat_le.mpr (by have := UInt64.le_iff_toNat_le.mp h1; omega))
    rw [this]
  | succ d ih =>
    intro k k' n hd h1 h2 ha
    have hk1 := UInt64.le_iff_toNat_le.mp h1
    have hk2 := UInt64.le_iff_toNat_le.mp h2
    have hlt : k < n := UInt64.lt_iff_toNat_lt.mpr (by omega)
    have hc : byteW b k < 0x80 := by
      simp only [byteW, Array.getD_eq_getD_getElem?]
      by_cases hs : k.toNat < b.size
      · have := ha k.toNat (Nat.le_refl _) (by omega) hs
        simp only [Array.getElem?_eq_getElem hs, Option.getD_some]
        rw [getElem!_pos b k.toNat hs] at this
        exact UInt64.lt_iff_toNat_lt.mpr (by simpa using UInt8.lt_iff_toNat_lt.mp this)
      · simp [Array.getElem?_eq_none (by omega : b.size ≤ k.toNat)]
    have hu : utf8CharN b k n = (byteW b k, 1) := by simp [utf8CharN, hc]
    have hk1' : (k + 1).toNat = k.toNat + 1 := by
      rw [UInt64.toNat_add]; simp; have := n.toNat_lt; omega
    rw [utf8ValidN_step b k n (k + 1) hlt (by rw [hu]; simp)
      (by rw [hu]; exact UInt64.lt_iff_toNat_lt.mpr (by simp only; omega)) (by rw [hu])]
    exact ih (k + 1) k' n (by omega) (UInt64.le_iff_toNat_le.mpr (by omega)) h2
      (fun x hx1 hx2 hx3 => ha x (by omega) hx2 hx3)

/-- Validity from the first non-ASCII byte on. -/
theorem utf8ValidN_scan (b : Array UInt8) (k n : Word) (hk : k ≤ n) :
    utf8ValidN b k n = utf8ValidN b (UInt64.ofNat (scanN b hiC k.toNat n.toNat)) n := by
  have hk' := UInt64.le_iff_toNat_le.mp hk
  have h1 := scanN_ge b hiC k.toNat n.toNat
  have h2 := scanN_le_end b hiC k.toNat n.toNat hk'
  have hlt : scanN b hiC k.toNat n.toNat < 2 ^ 64 := by have := n.toNat_lt; omega
  refine utf8ValidN_skip b _ k _ n rfl ?_ ?_ ?_
  · exact UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_ofNat_of_lt' hlt]; omega)
  · exact UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_ofNat_of_lt' hlt]; omega)
  · intro x hx1 hx2 _
    rw [UInt64.toNat_ofNat_of_lt' hlt] at hx2
    have := scanN_before b hiC n.toNat k.toNat x hx1 hx2
    exact Classical.byContradiction fun hn =>
      (hiC_mem _).mpr (UInt8.not_lt.mp hn) this

/-- `k + (utf8CharN b k n).2` never wraps when `k < n` and `b.size < 2 ^ 63`: either `k` is
inside `b` (`< 2 ^ 63`, and the length is at most `4`, `utf8CharN_snd_le`), or `k` is past the
end (`byteW` reads `0`, forcing the one-byte ASCII branch, length `1`), and then `k < n` (`n` a
`Word`, so `n.toNat < 2 ^ 64`) keeps `k` below the maximum. Discharges `utf8ValidN_step`'s `hw`
unconditionally, since `utf8Valid_spec` takes no bound on `k`, `n`. -/
theorem utf8CharN_no_wrap (b : Array UInt8) (hb : b.size < 2 ^ 63) (k n : Word) (h : k < n)
    (hl : (utf8CharN b k n).2 ≠ 0) : k < k + (utf8CharN b k n).2 := by
  rw [UInt64.lt_iff_toNat_lt] at h
  have hn : n.toNat < 2 ^ 64 := n.toNat_lt
  rcases Nat.lt_or_ge k.toNat b.size with hk | hk
  · have h4 := L.Scan.Utf8.utf8CharN_snd_le b k n
    rw [UInt64.le_iff_toNat_le] at h4
    have h4' : (4 : Word).toNat = 4 := by decide
    rw [h4'] at h4
    have hl' : (utf8CharN b k n).2.toNat ≠ 0 := by
      intro hc; apply hl
      have : (utf8CharN b k n).2.toNat = (0 : Word).toNat := by simpa using hc
      exact UInt64.toNat_inj.mp this
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
    omega
  · have hc0 : byteW b k = 0 := by simp [byteW, Array.getD, Nat.not_lt.mpr hk]
    have heq : utf8CharN b k n = (0, 1) := by simp [utf8CharN, hc0]
    rw [heq] at hl ⊢
    simp only
    have h1' : (1 : Word).toNat = 1 := by decide
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, h1']
    omega

grind_pattern [lang_grind] utf8CharN_no_wrap => utf8CharN b k n

/-! ## Bytes of the body, hexadecimal digits -/

/-- Rust's `byte_at` on the string body `[_, e)`: the byte at `k`, `0` from `e` on. -/
def byteE (b : Array UInt8) (e k : Word) : Word := if k < e then byteW b k else 0

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:83-87 ConLeche.Frontend.byteAt -/
-- con-leche: CHANGED since b3998526 — below `ConLeche.Frontend.byteAt`, `ConLeche.Frontend.usizeInBounds` changed; re-check the L code and its proofs, then delete this line
@[no_expose] def byteIn : FunDecl := lfn (k, e) {
  if k < e { return IN.u8[k] };
  return 0
}

/-- Rust's `hex_val`: `(1, value)` for a hexadecimal digit, `(0, 0)` otherwise. -/
def hexValN (c : Word) : Word × Word :=
  if 48 ≤ c ∧ c ≤ 57 then (1, c - 48)
  else if 97 ≤ c ∧ c ≤ 102 then (1, c - 87)
  else if 65 ≤ c ∧ c ≤ 70 then (1, c - 55)
  else (0, 0)

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:567-573 ConLeche.Frontend.hexVal -/
@[no_expose, l_impl ConLeche.Frontend.hexVal]
def hexVal : FunDecl := lfn (c) {
  if 48 <= c && c <= 57 { return (1, c - 48) };
  if 97 <= c && c <= 102 { return (1, c - 87) };
  if 65 <= c && c <= 70 { return (1, c - 55) };
  return (0, 0)
}

/-- Rust's `hex4`: the value of the four hexadecimal digits at `j` (in the body `[_, e)`). -/
def hex4N (b : Array UInt8) (e j : Word) : Word × Word :=
  let a := hexValN (byteE b e j)
  let x := hexValN (byteE b e (j + 1))
  let y := hexValN (byteE b e (j + 2))
  let z := hexValN (byteE b e (j + 3))
  if a.1 = 0 ∨ x.1 = 0 ∨ y.1 = 0 ∨ z.1 = 0 then (0, 0)
  else (1, ((a.2 * 16 + x.2) * 16 + y.2) * 16 + z.2)

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:588-594 ConLeche.Frontend.hex4 -/
@[no_expose, l_impl ConLeche.Frontend.hex4]
def hex4 : FunDecl := lfn (j, e) locals (c, ok, a, x, y, z) {
  c := call byte_in(j, e);
  (ok, a) := call hex_val(c);
  if ok == 0 { return (0, 0) };
  c := call byte_in(j + 1, e);
  (ok, x) := call hex_val(c);
  if ok == 0 { return (0, 0) };
  c := call byte_in(j + 2, e);
  (ok, y) := call hex_val(c);
  if ok == 0 { return (0, 0) };
  c := call byte_in(j + 3, e);
  (ok, z) := call hex_val(c);
  if ok == 0 { return (0, 0) };
  return (1, ((a * 16 + x) * 16 + y) * 16 + z)
}

/-! ## `unescape` -/

def unescapeLoop : Stmt := lblk (j, e, r, c, d, ok, v) {
  while j < len(IN.u8) && j < e {
    c := IN.u8[j];
    if c != 92 {
      j += 1
    } else {
      ok := call utf8_valid(r, j);
      if ok == 0 { return 18446744073709551615 };
      d := call byte_in(j + 1, e);
      if d == 34 || d == 92 || d == 47 || d == 98 || d == 102 || d == 110 || d == 114 || d == 116 {
        j += 2
      } else {
        if d != 117 { return 0 };
        (ok, v) := call hex4(j + 2, e);
        if ok == 0 { return 0 };
        d := call u_next(j, e, v);
        if d == 18446744073709551614 { return 18446744073709551614 };
        if d <= j { return 0 };
        j := d
      };
      r := j
    }
  }
}

/-- Where a `\u` escape at `j` with value `v` continues (`unescapeGo`'s surrogate handling, as its
own function to keep the loop body short): `j + 6` for a scalar value, `j + 12` for a high
surrogate followed by a `\u` escape of a low one; `badSurW` for a low surrogate or a high one
without its pair (con-leche's `badSurrogate`), `0` (no progress: con-leche's `badEscape`) for a
high one followed by `\u` without four hexadecimal digits. -/
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:606-655 ConLeche.Frontend.unescapeGo
-- con-leche: CHANGED since b3998526 — below `ConLeche.Frontend.unescapeGo`, `ConLeche.Frontend.usizeInBounds` changed; re-check the L code and its proofs, then delete this line
@[no_expose] def uNext : FunDecl := lfn (j, e, v) locals (c, d, ok, w) {
  if v < 0xD800 || 0xE000 <= v { return j + 6 };
  if 0xDC00 <= v { return 18446744073709551614 };
  c := call byte_in(j + 6, e);
  d := call byte_in(j + 7, e);
  if c == 92 && d == 117 {
    (ok, w) := call hex4(j + 8, e);
    if ok == 0 { return 0 };
    if 0xDC00 <= w && w < 0xE000 { return j + 12 }
  };
  return 18446744073709551614
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:606-655 ConLeche.Frontend.unescapeGo -/
-- con-leche: CHANGED since b3998526 — below `ConLeche.Frontend.unescapeGo`, `ConLeche.Frontend.usizeInBounds` changed; re-check the L code and its proofs, then delete this line
-- con-leche: CHANGED since b3998526 — below `ConLeche.Frontend.runEnd`, `ConLeche.Frontend.usizeInBounds`, `ConLeche.Frontend.usizeStep` changed; re-check the L code and its proofs, then delete this line
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:575-586 ConLeche.Frontend.escChar
-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:596-604 ConLeche.Frontend.runEnd
@[no_expose, l_impl ConLeche.Frontend.unescapeGo ConLeche.Frontend.escChar ConLeche.Frontend.runEnd]
def unescape : FunDecl := lfn (j, e) locals (r, c, d, ok, v) {
  r := j;
  ⟪unescapeLoop⟫;
  ok := call utf8_valid(r, e);
  if ok == 0 { return 18446744073709551615 };
  return 1
}

/-- Where an escape at `j` that is a `\u` escape with value `v` (`hex4N`) continues: after the
six bytes for a scalar value, after twelve for a high surrogate followed by a `\u` escape of a low
one; `badSurW` for a surrogate without its pair, `0` for a second `\u` without its digits. -/
def uNextN (b : Array UInt8) (e j v : Word) : Word :=
  if v < 0xD800 ∨ 0xE000 ≤ v then j + 6
  else if 0xDC00 ≤ v then badSurW
  else if byteE b e (j + 6) = 92 ∧ byteE b e (j + 7) = 117 then
    if (hex4N b e (j + 8)).1 = 0 then 0
    else if 0xDC00 ≤ (hex4N b e (j + 8)).2 ∧ (hex4N b e (j + 8)).2 < 0xE000 then j + 12
    else badSurW
  else badSurW

/-- What the last raw run `[r, e)` makes of the string: `1` if it is UTF-8, else `badUtf8W`. -/
def runEndN (b : Array UInt8) (r e : Word) : Word := if utf8ValidN b r e = 0 then badUtf8W else 1

attribute [local lang_grind] runEndN

/-- `1` if the body `[j, e)` (the current raw run starting at `r`) is a valid string, else the
failure con-leche's `unescapeGo` reports, as a word: `badUtf8W` for a raw run that is not UTF-8,
`badSurW` for a `\u` escape of a surrogate that is not the first half of a pair, `0` for any other
(a bad escape). The guards `j < j'` are con-leche's (`unescapeGo`), there for termination. -/
def unescN (b : Array UInt8) (j e r : Word) : Word :=
  if h : j < UInt64.ofNat b.size ∧ j < e then
    if byteW b j ≠ 92 then
      if j < j + 1 then unescN b (j + 1) e r else 0
    else if utf8ValidN b r j = 0 then badUtf8W
    else
      let d := byteE b e (j + 1)
      if d = 34 ∨ d = 92 ∨ d = 47 ∨ d = 98 ∨ d = 102 ∨ d = 110 ∨ d = 114 ∨ d = 116 then
        if j < j + 2 then unescN b (j + 2) e (j + 2) else 0
      else if d ≠ 117 then 0
      else if (hex4N b e (j + 2)).1 = 0 then 0
      else if uNextN b e j (hex4N b e (j + 2)).2 = badSurW then badSurW
      else if j < uNextN b e j (hex4N b e (j + 2)).2 then
        unescN b (uNextN b e j (hex4N b e (j + 2)).2) e (uNextN b e j (hex4N b e (j + 2)).2)
      else 0
  else runEndN b r e
termination_by b.size - j.toNat
decreasing_by
  all_goals
    have := lt_of_lt_ofNat h.1
    rename_i hj
    rw [UInt64.lt_iff_toNat_lt] at hj
    omega

section
variable (b : Array UInt8) (j e r : Word)

/-! `j + 1`, `j + 2`, `j + 6` do not wrap when `j` is inside `b` (`< 2 ^ 63`): the
small-offset analogue of `utf8CharN_no_wrap` above, needed for the termination guards `j < j + …`
inside `unescN` (the loop reaches these only once it has read `b[j]`, so `j` is
always in bounds there). -/

theorem lt_add1_of_lt_size (hj : j.toNat < b.size) (hb : b.size < 2 ^ 63) : j < j + 1 := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  have : (1 : Word).toNat = 1 := by decide
  omega
theorem lt_add2_of_lt_size (hj : j.toNat < b.size) (hb : b.size < 2 ^ 63) : j < j + 2 := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  have : (2 : Word).toNat = 2 := by decide
  omega
theorem lt_add6_of_lt_size (hj : j.toNat < b.size) (hb : b.size < 2 ^ 63) : j < j + 6 := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
  have : (6 : Word).toNat = 6 := by decide
  omega

grind_pattern [lang_grind] lt_add1_of_lt_size => j + (1 : Word), UInt64.ofNat b.size
grind_pattern [lang_grind] lt_add2_of_lt_size => j + (2 : Word), UInt64.ofNat b.size
grind_pattern [lang_grind] lt_add6_of_lt_size => j + (6 : Word), UInt64.ofNat b.size

/-! One guarded equation per reachable arm (DESIGN.md, "Proof recipe", item 5). The recursive
arms take the next position as a variable `j'` with an equation, with the read `byteW b j` (or
`b[j.toNat]` through `L.Scan.Utf8.byteW_lt`) in the pattern so `grind` does not unroll further
than the program has read. -/

theorem unescN_end (h : ¬ (j < UInt64.ofNat b.size ∧ j < e)) :
    unescN b j e r = runEndN b r e := by
  rw [unescN]; simp [h]

/-- Split in two, matching the program's short-circuit `j < len(IN.u8) && j < e` (as
`hasEscapeN_past`/`hasEscapeN_end` do for the same shape in `Leaves.lean`): `grind` sees one of
these two separate facts, not a negated conjunction, when the loop guard evaluates to `false`. -/
theorem unescN_end1 (h : ¬ j < UInt64.ofNat b.size) : unescN b j e r = runEndN b r e :=
  unescN_end b j e r (fun hc => h hc.1)
theorem unescN_end2 (_h1 : j < UInt64.ofNat b.size) (h2 : ¬ j < e) :
    unescN b j e r = runEndN b r e := unescN_end b j e r (fun hc => h2 hc.2)

theorem unescN_plain (j' : Word) (hj' : j' = j + 1) (h1 : j < UInt64.ofNat b.size) (h2 : j < e)
    (hc : byteW b j ≠ 92) (hw : j < j + 1) : unescN b j e r = unescN b j' e r := by
  subst hj'; rw [unescN]; simp [h1, h2, hc, hw]

theorem unescN_bad_run (h1 : j < UInt64.ofNat b.size) (h2 : j < e) (hc : byteW b j = 92)
    (hbad : utf8ValidN b r j = 0) : unescN b j e r = badUtf8W := by
  rw [unescN]; simp [h1, h2, hc, hbad]

theorem unescN_simple_esc (j' : Word) (hj' : j' = j + 2) (h1 : j < UInt64.ofNat b.size)
    (h2 : j < e) (hc : byteW b j = 92) (hok : utf8ValidN b r j ≠ 0)
    (hd : byteE b e (j + 1) = 34 ∨ byteE b e (j + 1) = 92 ∨ byteE b e (j + 1) = 47 ∨
      byteE b e (j + 1) = 98 ∨ byteE b e (j + 1) = 102 ∨ byteE b e (j + 1) = 110 ∨
      byteE b e (j + 1) = 114 ∨ byteE b e (j + 1) = 116) (hw : j < j + 2) :
    unescN b j e r = unescN b j' e j' := by
  subst hj'; rw [unescN]; simp [h1, h2, hc, hok, hd, hw]

theorem unescN_bad_escchar (h1 : j < UInt64.ofNat b.size) (h2 : j < e) (hc : byteW b j = 92)
    (hok : utf8ValidN b r j ≠ 0)
    (hd1 : ¬ (byteE b e (j + 1) = 34 ∨ byteE b e (j + 1) = 92 ∨ byteE b e (j + 1) = 47 ∨
      byteE b e (j + 1) = 98 ∨ byteE b e (j + 1) = 102 ∨ byteE b e (j + 1) = 110 ∨
      byteE b e (j + 1) = 114 ∨ byteE b e (j + 1) = 116))
    (hd2 : byteE b e (j + 1) ≠ 117) : unescN b j e r = 0 := by
  rw [unescN]; simp [h1, h2, hc, hok, hd1, hd2]

theorem unescN_bad_hex4 (h1 : j < UInt64.ofNat b.size) (h2 : j < e) (hc : byteW b j = 92)
    (hok : utf8ValidN b r j ≠ 0)
    (_hd1 : ¬ (byteE b e (j + 1) = 34 ∨ byteE b e (j + 1) = 92 ∨ byteE b e (j + 1) = 47 ∨
      byteE b e (j + 1) = 98 ∨ byteE b e (j + 1) = 102 ∨ byteE b e (j + 1) = 110 ∨
      byteE b e (j + 1) = 114 ∨ byteE b e (j + 1) = 116))
    (hd2 : byteE b e (j + 1) = 117) (hhex : (hex4N b e (j + 2)).1 = 0) :
    unescN b j e r = 0 := by
  rw [unescN]; simp [h1, h2, hc, hok, hd2, hhex]

theorem unescN_u_esc (j' : Word) (hj' : j' = uNextN b e j (hex4N b e (j + 2)).2)
    (h1 : j < UInt64.ofNat b.size) (h2 : j < e) (hc : byteW b j = 92)
    (hok : utf8ValidN b r j ≠ 0)
    (_hd1 : ¬ (byteE b e (j + 1) = 34 ∨ byteE b e (j + 1) = 92 ∨ byteE b e (j + 1) = 47 ∨
      byteE b e (j + 1) = 98 ∨ byteE b e (j + 1) = 102 ∨ byteE b e (j + 1) = 110 ∨
      byteE b e (j + 1) = 114 ∨ byteE b e (j + 1) = 116))
    (hd2 : byteE b e (j + 1) = 117) (hhex : (hex4N b e (j + 2)).1 ≠ 0)
    (hs : uNextN b e j (hex4N b e (j + 2)).2 ≠ badSurW)
    (hw : j < uNextN b e j (hex4N b e (j + 2)).2) : unescN b j e r = unescN b j' e j' := by
  subst hj'; rw [unescN]; simp [h1, h2, hc, hok, hd2, hhex, hs, hw]

theorem unescN_u_sur (h1 : j < UInt64.ofNat b.size) (h2 : j < e) (hc : byteW b j = 92)
    (hok : utf8ValidN b r j ≠ 0)
    (_hd1 : ¬ (byteE b e (j + 1) = 34 ∨ byteE b e (j + 1) = 92 ∨ byteE b e (j + 1) = 47 ∨
      byteE b e (j + 1) = 98 ∨ byteE b e (j + 1) = 102 ∨ byteE b e (j + 1) = 110 ∨
      byteE b e (j + 1) = 114 ∨ byteE b e (j + 1) = 116))
    (hd2 : byteE b e (j + 1) = 117) (hhex : (hex4N b e (j + 2)).1 ≠ 0)
    (hs : uNextN b e j (hex4N b e (j + 2)).2 = badSurW) : unescN b j e r = badSurW := by
  rw [unescN]; simp [h1, h2, hc, hok, hd2, hhex, hs]

theorem unescN_u_bad (h1 : j < UInt64.ofNat b.size) (h2 : j < e) (hc : byteW b j = 92)
    (hok : utf8ValidN b r j ≠ 0)
    (_hd1 : ¬ (byteE b e (j + 1) = 34 ∨ byteE b e (j + 1) = 92 ∨ byteE b e (j + 1) = 47 ∨
      byteE b e (j + 1) = 98 ∨ byteE b e (j + 1) = 102 ∨ byteE b e (j + 1) = 110 ∨
      byteE b e (j + 1) = 114 ∨ byteE b e (j + 1) = 116))
    (hd2 : byteE b e (j + 1) = 117) (hhex : (hex4N b e (j + 2)).1 ≠ 0)
    (hs : uNextN b e j (hex4N b e (j + 2)).2 ≠ badSurW)
    (hw : ¬ j < uNextN b e j (hex4N b e (j + 2)).2) : unescN b j e r = 0 := by
  rw [unescN]; simp [h1, h2, hc, hok, hd2, hhex, hs, hw]

grind_pattern [lang_grind] unescN_end => unescN b j e r
grind_pattern [lang_grind] unescN_end1 => unescN b j e r
grind_pattern [lang_grind] unescN_end2 => unescN b j e r
grind_pattern [lang_grind] unescN_plain => unescN b j e r, b[j.toNat], unescN b j' e r
grind_pattern [lang_grind] unescN_bad_run => unescN b j e r, b[j.toNat]
grind_pattern [lang_grind] unescN_simple_esc => unescN b j e r, b[j.toNat], unescN b j' e j'
grind_pattern [lang_grind] unescN_bad_escchar => unescN b j e r, b[j.toNat]
grind_pattern [lang_grind] unescN_bad_hex4 => unescN b j e r, b[j.toNat]
grind_pattern [lang_grind] unescN_u_esc => unescN b j e r, b[j.toNat], unescN b j' e j'
grind_pattern [lang_grind] unescN_u_bad => unescN b j e r, b[j.toNat], uNextN b e j (hex4N b e (j + 2)).2
grind_pattern [lang_grind] unescN_u_sur => unescN b j e r, b[j.toNat], uNextN b e j (hex4N b e (j + 2)).2

end

/-! ## `scan_string` -/

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:657-677 ConLeche.Frontend.scanString -/
@[no_expose, l_impl ConLeche.Frontend.scanString]
def scanString : FunDecl := lfn (i) locals (e, h, ok) {
  if i < len(IN.u8) && IN.u8[i] == 34 {
    e := call str_close(i + 1);
    if e == 0 { return 0 };
    h := call has_escape(i + 1, e);
    if h != 0 { ok := call unescape(i + 1, e) } else {
      ok := call utf8_valid(i + 1, e);
      if ok == 0 { ok := 18446744073709551615 }
    };
    if ok != 1 { return ok };
    return e + 1
  };
  return 0
}

/-- con-leche's `scanString`, validating only: the position after the closing quote, or the
failure as a word (`badUtf8W`, `badSurW` for a string that is no `String`, else `0`). -/
def scanStringN (b : Array UInt8) (i : Word) : Word :=
  if i < UInt64.ofNat b.size ∧ byteW b i = 34 then
    if UInt64.ofNat (strCloseN b (i + 1).toNat) = 0 then 0
    else if UInt64.ofNat (hasEscapeN b (i + 1).toNat (UInt64.ofNat (strCloseN b (i + 1).toNat)).toNat) ≠ 0 then
      if unescN b (i + 1) (UInt64.ofNat (strCloseN b (i + 1).toNat)) (i + 1) ≠ 1 then
        unescN b (i + 1) (UInt64.ofNat (strCloseN b (i + 1).toNat)) (i + 1)
      else UInt64.ofNat (strCloseN b (i + 1).toNat) + 1
    else if utf8ValidN b (i + 1) (UInt64.ofNat (strCloseN b (i + 1).toNat)) = 0 then badUtf8W
    else UInt64.ofNat (strCloseN b (i + 1).toNat) + 1
  else 0

/-! ## Specs -/

section specs
variable (p : Prog) (b : Array UInt8) (hb : b.size < 2 ^ 63)
    (hpc : p.lookup "utf8_char" = some L.Scan.Utf8.utf8Char)
    (hpv : p.lookup "utf8_valid" = some utf8Valid)
    (hpb : p.lookup "byte_in" = some byteIn)
    (hph : p.lookup "hex_val" = some hexVal)
    (hp4 : p.lookup "hex4" = some hex4)
    (hpx : p.lookup "u_next" = some uNext)
    (hpu : p.lookup "unescape" = some unescape)
    (hps : p.lookup "str_close" = some L.Examples.strClose)
    (hpe : p.lookup "has_escape" = some L.Scan.Leaves.hasEscape)
    (hpt : p.lookup "scan_string" = some scanString)
include hb

include hpc in
theorem utf8ValidLoop_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) :
    ⦃fun s => s = s₀⦄
    exec p n utf8ValidLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [1] = [utf8ValidN b (s₀.loc 0) (s₀.loc 1)]; ⊤⦄ := by
  induction n generalizing s₀ with
  | zero => vcgen [exec] <;> grind
  | succ n ih =>
    rw [exec, step_while (w := utf8ValidLoop) rfl]
    have hsc : ∀ k e : Word, k < e → utf8ValidN b k e = utf8ValidN b (UInt64.ofNat (scanN b hiC k.toNat e.toNat)) e :=
      fun k e h => utf8ValidN_scan b k e (UInt64.le_of_lt h)
    sym only [lang_grind] =>
      vcgen [step, evalE, evalC, evalArgs, setLoc, setLocs, L.Scan.Utf8.utf8Char_spec p hpc b n, ih] <;>
      finish [Mem.src8]

include hpc hpv in
theorem utf8Valid_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (k e : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "utf8_valid" [k, e]
    ⦃fun r s' => s' = s₀ ∧ r = [utf8ValidN b k e]; ⊤⦄ := by
  rw [invoke_eq _ hpv]
  simp only [callFn, utf8Valid]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind] =>
      vcgen [exec, step, evalE, evalArgs, fun s₀ hm => Triple.step_exec (utf8ValidLoop_spec p b hb hpc (n + 1) s₀ hm)] <;> finish

section hex4

omit hb in
include hpb in
attribute [local lang_grind] byteE in
theorem byteIn_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (k e : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "byte_in" [k, e]
    ⦃fun r s' => s' = s₀ ∧ r = [byteE b e k]; ⊤⦄ := by
  rw [invoke_eq _ hpb]
  simp only [callFn, byteIn]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind] => vcgen [exec, step, evalE, evalC, evalArgs, ld8] <;> finish

omit hb in
include hph in
attribute [local lang_grind] hexValN in
@[refines ConLeche.Frontend.hexVal]
theorem hexVal_spec (n : Nat) (s₀ : St) (c : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "hex_val" [c]
    ⦃fun r s' => s' = s₀ ∧ r = [(hexValN c).1, (hexValN c).2]; ⊤⦄ := by
  rw [invoke_eq _ hph]
  simp only [callFn, hexVal]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind] => vcgen [exec, step, evalE, evalC, evalArgs] <;> finish

/- `hex4_spec`: four chained calls nest the state terms deeper than
`grind`'s default generation limit (`gen := 8`); with `sym (gen := 24)` they go through. The
callees' models (`byteE`, `hexValN`) stay folded. -/

attribute [local lang_grind] hex4N

omit hb in
include hpb hph hp4 in
theorem hex4_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (j e : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "hex4" [j, e]
    ⦃fun r s' => s' = s₀ ∧ r = [(hex4N b e j).1, (hex4N b e j).2]; ⊤⦄ := by
  rw [invoke_eq _ hp4]
  simp only [callFn, hex4]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    vcgen [exec, step, L.evalE_spec, L.evalC_spec, evalArgs, setLoc, setLocs,
      byteIn_spec p b hpb n, hexVal_spec p hph n]
    all_goals clear hpb hph hp4
    all_goals subst_vars
    all_goals simp only [Cond.pval, Expr.pval, St.setLoc_loc, L.St.setLoc_mem, St.setLocs_nil,
        St.setLocs_cons, List.headD_cons, List.tail_cons, Locals.init, List.getD_cons_zero,
        List.getD_cons_succ, Cmp.eval, BinOp.eval, beq_iff_eq] at *
    all_goals grind (splits := 40) [lang_grind, hex4N]

end hex4

omit hb in
include hpb hph hp4 hpx in
attribute [local lang_grind] uNextN in
theorem uNext_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (j e v : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "u_next" [j, e, v]
    ⦃fun r s' => s' = s₀ ∧ r = [uNextN b e j v]; ⊤⦄ := by
  rw [invoke_eq _ hpx]
  simp only [callFn, uNext]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    vcgen [exec, step, L.evalE_spec, L.evalC_spec, evalArgs, setLoc, setLocs,
      byteIn_spec p b hpb n, hex4_spec p b hpb hph hp4 n]
    all_goals clear hpb hph hp4 hpx
    all_goals subst_vars
    all_goals simp only [Cond.pval, Expr.pval, St.setLoc_loc, L.St.setLoc_mem, St.setLocs_nil,
        St.setLocs_cons, List.headD_cons, List.tail_cons, Locals.init, List.getD_cons_zero,
        List.getD_cons_succ, Cmp.eval, BinOp.eval, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq] at *
    all_goals grind (splits := 40) [lang_grind, uNextN]

/- `unescapeLoop_spec`: as for `hex4`, the calls of one `\u` iteration need a generation
limit above `grind`'s default. -/

include hpc hpv hpb hph hp4 hpx in
set_option maxHeartbeats 1000000 in
theorem unescapeLoop_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ s.mem.arr8 IN = b⦄
    exec p n unescapeLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ s'.loc 1 = s₀.loc 1 ∧ r ≠ .brk ∧
      r.retOr [runEndN b (s'.loc 2) (s₀.loc 1)] =
        [unescN b (s₀.loc 0) (s₀.loc 1) (s₀.loc 2)]; ⊤⦄ := by
  induction n generalizing s₀ with
  | zero => vcgen [exec] <;> grind
  | succ n ih =>
    rw [exec, step_while (w := unescapeLoop) rfl]
    sym (gen := 16) only [lang_grind, Cond.pval, Expr.pval, Cmp.eval] =>
      vcgen [step, evalE, L.evalC_spec, evalArgs, setLoc, setLocs, ld8, ih,
        utf8Valid_spec p b hb hpc hpv n, byteIn_spec p b hpb n,
        hex4_spec p b hpb hph hp4 n, uNext_spec p b hpb hph hp4 hpx n] <;> finish

include hpc hpv hpb hph hp4 hpx hpu in
theorem unescape_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (j e : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "unescape" [j, e]
    ⦃fun r s' => s' = s₀ ∧ r = [unescN b j e j]; ⊤⦄ := by
  rw [invoke_eq _ hpu]
  simp only [callFn, unescape]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs,
        fun s₀ => Triple.step_exec (unescapeLoop_spec p b hb hpc hpv hpb hph hp4 hpx (n + 1) s₀),
        utf8Valid_spec p b hb hpc hpv n] <;> finish

attribute [local lang_grind] scanStringN

include hpc hpv hpb hph hp4 hpx hpu hps hpe hpt in
@[refines_part ConLeche.Frontend.scanString "validity"]
theorem scanString_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "scan_string" [i]
    ⦃fun r s' => s' = s₀ ∧ r = [scanStringN b i]; ⊤⦄ := by
  rw [invoke_eq _ hpt]
  simp only [callFn, scanString]
  have hb64 : b.size < 2 ^ 64 := by omega
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    sym only [lang_grind, L.Scan.lt_of_lt_ofNat, L.Scan.toNat_add_one_of_lt_ofNat] =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs, ld8,
        L.Examples.strClose_spec p hps b hb64 n,
        L.Scan.Leaves.hasEscape_spec p hpe b hb64 n,
        unescape_spec p b hb hpc hpv hpb hph hp4 hpx hpu n,
        utf8Valid_spec p b hb hpc hpv n] <;> finish [utf8ValidN_01]

end specs

end L.Scan.Str

namespace L.Scan.Str

/-- The program, as `#eval`-able code. -/
def strProg : Prog := [("str_close", L.Examples.strClose), ("has_escape", L.Scan.Leaves.hasEscape),
  ("utf8_char", L.Scan.Utf8.utf8Char), ("utf8_valid", utf8Valid), ("byte_in", byteIn),
  ("hex_val", hexVal), ("hex4", hex4), ("u_next", uNext), ("unescape", unescape),
  ("scan_string", scanString)]

/-- `scan_string(0)` on the bytes `bs` with the L program. -/
def runStrB (bs : List UInt8) : Option Word :=
  match run strProg 10000 "scan_string" [0] (Mem.ofBytes [(IN, bs.toArray)]) with
  | .ok ([e], _) => some e
  | _ => none

/-- `scan_string(0)` on `s` with the L program. -/
def runStr (s : String) : Option Word := runStrB s.toUTF8.data.toList

-- con-leche's `scanString`, on inputs with escapes, surrogates, and invalid syntax: the position
-- after the closing quote, or the failure (`0`, `badSurW = 2 ^ 64 - 2`, `badUtf8W = 2 ^ 64 - 1`).
#guard runStr "\"abc\"" == some 5
#guard runStr "\"a\\u0041\"" == some 9
#guard runStr "\"\\ud83d\\ude00x\"" == some 15
#guard runStr "\"\\u00\"" == some 0
#guard runStr "\"\\x\"" == some 0
-- a surrogate escape that is not the first half of a pair followed by its second (con-leche #639)
#guard runStr "\"\\ud83d\"" == some 18446744073709551614
#guard runStr "\"\\ude00\"" == some 18446744073709551614
#guard runStr "\"\\ude00\\ud83d\"" == some 18446744073709551614
#guard runStr "\"\\ud83d\\u0041\"" == some 18446744073709551614
#guard runStr "\"\\ud83d\\uDE0\"" == some 0
#guard runStr "\"\\ud83d\\uDE00\"" == some 14
-- bytes that are not UTF-8, without and with an escape
#guard runStrB [34, 0xff, 34] == some 18446744073709551615
#guard runStrB [34, 0xc0, 0x80, 92, 110, 34] == some 18446744073709551615
#guard runStrB [34, 92, 110, 0xed, 0xa0, 0x80, 34] == some 18446744073709551615

end L.Scan.Str
