module

public import ConLeche.Frontend.Scan.Scanner

@[expose] public section

/-!
# The slow paths of the line scanner: what they compute

con-leche's scanner (task #641) reads a key, a `binderInfo` or `hints` spelling and a `natVal`
digit string in place, and only when that fails decodes the string (`unescapeGo`, `scanString`)
and looks the text up: a key by `Key.ofString`, a spelling by `BinderInfoRec.ofString?` /
`HintsRec.ofString?`, digits by `decimalValue?`; a `byteArrayVal` literal is always decoded
and read by `hexValue?`. This module states those slow paths on the
model's byte array (`Array UInt8`, word positions), as con-leche computes them; the L code that
computes them (`ConAgua.Scan.Esc`) is proved against these definitions, and the scanner models
(`nextMemberN`, `binderInfoN`, `hintsN`, `quotedNatN`) use them in their slow arms.

`ESCW` is the constant byte string the L code compares decoded text with: con-leche's 71 key
spellings in `keyTable`'s order (`escKeyLen` their lengths), then the binder infos `default`,
`implicit`, `strictImplicit`, `instImplicit` and the hint `abbrev` (`opaque` is a key, at 294).
-/

namespace L.Scan.Esc

open ConLeche.Frontend

/-- The spellings, concatenated (see the module doc). -/
def ESCW : List UInt8 :=
  [97, 108, 108, 97, 112, 112, 97, 114, 103, 97, 120, 105, 111, 109, 98, 105, 110, 100, 101, 114, 73, 110, 102, 111,
   98, 111, 100, 121, 98, 118, 97, 114, 98, 121, 116, 101, 65, 114, 114, 97, 121, 86, 97, 108, 99, 105, 100, 120,
   99, 111, 110, 115, 116, 99, 116, 111, 114, 99, 116, 111, 114, 115, 100, 101, 102, 102, 110, 102, 111, 114, 97, 108,
   108, 69, 104, 97, 115, 69, 116, 97, 104, 97, 115, 76, 97, 114, 103, 101, 69, 108, 105, 109, 104, 97, 115, 80,
   114, 111, 106, 101, 99, 116, 105, 111, 110, 115, 104, 105, 110, 116, 115, 105, 105, 100, 120, 105, 101, 105, 108, 105,
   109, 97, 120, 105, 110, 105, 110, 100, 117, 99, 116, 105, 110, 100, 117, 99, 116, 105, 118, 101, 105, 115, 73, 109,
   112, 114, 101, 100, 105, 99, 97, 116, 105, 118, 101, 105, 115, 75, 105, 115, 82, 101, 99, 105, 115, 82, 101, 102,
   108, 101, 120, 105, 118, 101, 105, 115, 85, 110, 115, 97, 102, 101, 107, 107, 105, 110, 100, 108, 97, 109, 108, 101,
   116, 69, 108, 101, 118, 101, 108, 80, 97, 114, 97, 109, 115, 109, 97, 120, 109, 101, 116, 97, 110, 97, 109, 101,
   110, 97, 116, 86, 97, 108, 110, 102, 105, 101, 108, 100, 115, 110, 111, 110, 100, 101, 112, 110, 117, 109, 110, 117,
   109, 70, 105, 101, 108, 100, 115, 110, 117, 109, 73, 110, 100, 105, 99, 101, 115, 110, 117, 109, 77, 105, 110, 111,
   114, 115, 110, 117, 109, 77, 111, 116, 105, 118, 101, 115, 110, 117, 109, 78, 101, 115, 116, 101, 100, 110, 117, 109,
   80, 97, 114, 97, 109, 115, 111, 112, 97, 113, 117, 101, 112, 97, 114, 97, 109, 112, 114, 101, 112, 114, 111, 106,
   113, 117, 111, 116, 114, 101, 99, 115, 114, 101, 103, 117, 108, 97, 114, 114, 104, 115, 114, 117, 108, 101, 115, 115,
   97, 102, 101, 116, 121, 115, 111, 114, 116, 115, 116, 114, 115, 116, 114, 86, 97, 108, 115, 116, 114, 117, 99, 116,
   115, 117, 99, 99, 116, 104, 109, 116, 121, 112, 101, 116, 121, 112, 101, 78, 97, 109, 101, 116, 121, 112, 101, 115,
   117, 115, 118, 97, 108, 117, 101, 100, 101, 102, 97, 117, 108, 116, 105, 109, 112, 108, 105, 99, 105, 116, 115, 116,
   114, 105, 99, 116, 73, 109, 112, 108, 105, 99, 105, 116, 105, 110, 115, 116, 73, 109, 112, 108, 105, 99, 105, 116,
   97, 98, 98, 114, 101, 118]

theorem ESCW_length : ESCW.length = 438 := by decide +kernel

/-- The lengths of the 71 key spellings, in `keyTable`'s order. -/
def escKeyLen : List UInt8 :=
  [3, 3, 3, 5, 10, 4, 4, 12, 4, 5, 4, 5, 3, 2, 7, 6, 12, 14, 5, 1, 3, 2, 2, 4,
   2, 6, 9, 15, 3, 5, 11, 8, 1, 4, 3, 4, 11, 3, 4, 4, 6, 7, 6, 3, 9, 10, 9, 10,
   9, 9, 6, 5, 3, 4, 4, 4, 7, 3, 5, 6, 4, 3, 6, 6, 4, 3, 4, 8, 5, 2, 5]

/-- The text of the slice `(o, n)` of `ESCW`. -/
def escLit (o n : Nat) : String := String.ofList (((ESCW.drop o).take n).map fun c => Char.ofNat c.toNat)

/-- The offset of key spelling `t` (`0`-based) in `ESCW`. -/
def escKeyOff (t : Nat) : Nat := ((escKeyLen.take t).map UInt8.toNat).sum

-- a 438-byte literal list: the kernel's unfolding needs more depth than the default
set_option maxRecDepth 4000 in
/-- `ESCW` holds `keyTable`'s spellings, in order: spelling `t` is the key of constructor index
`t + 1` (`kUnknown` is `0`). -/
theorem escw_keyTable : (List.range 71).map (fun t => (escLit (escKeyOff t) (escKeyLen.getD t 0).toNat,
    t + 1)) = keyTable.map (fun p => (p.1, p.2.ctorIdx)) := by decide +kernel

/-- The body `[j, e)` of the input, decoded as con-leche decodes a string body. -/
def decN (b : Array UInt8) (j e : Nat) : Except ErrTag String :=
  unescapeGo ((ByteArray.mk b).extract j e) 0 ""

/-- con-leche's `keyOfMember` past `keyAt`: the body of the key whose quotes are at `i` and `ke`,
decoded and looked up by its spelling, as a key code (`0`: unknown, or not decodable). -/
def keySlowN (b : Array UInt8) (i ke : Nat) : Nat :=
  match decN b (i + 1) ke with
  | .ok s => (Key.ofString s).ctorIdx
  | .error _ => 0

/-- The body `[j, e)` decodes to the text of the slice `(o, n)` of `ESCW`: `1`, else `0`. -/
def escEqN (b : Array UInt8) (j e o n : Nat) : Nat :=
  match decN b j e with
  | .ok s => if s = escLit o n then 1 else 0
  | .error _ => 0

/-- The body `[j, e)` decodes to a non-empty string of decimal digits: `1`, else `0`. -/
def escDigitsN (b : Array UInt8) (j e : Nat) : Nat :=
  match decN b j e with
  | .ok s => if (decimalValue? s).isSome then 1 else 0
  | .error _ => 0

/-- The body `[j, e)` decodes to pairs of lowercase hexadecimal digits (con-leche's
`scanQuotedHex`, task 656: `hexValue?` of the decoded string): `1`, else `0`. -/
def escHexN (b : Array UInt8) (j e : Nat) : Nat :=
  match decN b j e with
  | .ok s => if (hexValue? s).isSome then 1 else 0
  | .error _ => 0

end L.Scan.Esc
