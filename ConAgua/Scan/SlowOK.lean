module

public import ConAgua.Scan.Values
public import ConAgua.Scan.Esc
public import ConAgua.Scan.Skip
public import ConAgua.L.ProgHas

@[expose] public section

/-!
# The scanner's one-hypothesis specs, from the program's lookups

The line scanners' specs take the slow paths (`L.Scan.Values.EscOK`: `esc_eq`, `esc_digits`, `esc_hex`,
`key_slow`, `scan_string`) and the header's skipper (`L.Scan.Skip.SkipOK`) as one hypothesis
each; here they are discharged from the program's function table.
-/

namespace L.Scan.SlowOK

open L

/-- Every function of the slow paths' and the skipper's call closures. -/
def slowFns : Prog :=
  [("utf8_char", L.Scan.Utf8.utf8Char), ("utf8_valid", L.Scan.Str.utf8Valid),
   ("byte_in", L.Scan.Str.byteIn), ("hex_val", L.Scan.Str.hexVal), ("hex4", L.Scan.Str.hex4),
   ("u_next", L.Scan.Str.uNext), ("unescape", L.Scan.Str.unescape),
   ("str_close", L.Examples.strClose), ("has_escape", L.Scan.Leaves.hasEscape),
   ("scan_string", L.Scan.Str.scanString), ("esc_next", L.Scan.Esc.escNext),
   ("esc_eq", L.Scan.Esc.escEq), ("esc_digits", L.Scan.Esc.escDigits),
   ("esc_hex", L.Scan.Esc.escHex),
   ("key_slow", L.Scan.Esc.keySlow), ("skip_ws", L.Scan.Leaves.skipWs),
   ("skip_digits", L.Scan.Leaves.skipDigits), ("number_end", L.Scan.Leaves.numberEnd),
   ("match_lit", L.Scan.Lit.matchLit), ("skip_value", L.Scan.Skip.skipValue),
   ("skip_array_rest", L.Scan.Skip.skipArrayRest), ("skip_elements", L.Scan.Skip.skipElements),
   ("skip_after_element", L.Scan.Skip.skipAfterElement),
   ("skip_object_rest", L.Scan.Skip.skipObjectRest), ("skip_members", L.Scan.Skip.skipMembers),
   ("skip_after_member", L.Scan.Skip.skipAfterMember)]

variable (p : Prog) (b : Array UInt8) (hb : b.size < 2 ^ 63) (hL : ProgHas p slowFns)
include hb hL

theorem escOK (h64 : System.Platform.numBits = 64) : L.Scan.Values.EscOK p b where
  eq n s₀ j e o l hm hje he hol :=
    L.Scan.Esc.escEq_spec p b hb (hL.get "byte_in") (hL.get "hex_val") (hL.get "hex4")
      (hL.get "esc_next") (hL.get "esc_eq") h64 n s₀ hm j e o l hje he hol
  digits n s₀ j e hm hje he :=
    L.Scan.Esc.escDigits_spec p b hb (hL.get "byte_in") (hL.get "hex_val") (hL.get "hex4")
      (hL.get "esc_next") (hL.get "esc_digits") h64 n s₀ hm j e hje he
  hex n s₀ j e hm hje he :=
    L.Scan.Esc.escHex_spec p b hb (hL.get "byte_in") (hL.get "hex_val") (hL.get "hex4")
      (hL.get "esc_next") (hL.get "esc_hex") h64 n s₀ hm j e hje he
  key n s₀ i ke hm hik he :=
    L.Scan.Esc.keySlow_spec p b hb (hL.get "byte_in") (hL.get "hex_val") (hL.get "hex4")
      (hL.get "esc_next") (hL.get "esc_eq") (hL.get "key_slow") h64 n s₀ hm i ke
      (UInt64.lt_iff_toNat_lt.mpr hik) he
  str n s₀ i hm :=
    L.Scan.Str.scanString_spec p b hb (hL.get "utf8_char") (hL.get "utf8_valid") (hL.get "byte_in")
      (hL.get "hex_val") (hL.get "hex4") (hL.get "u_next") (hL.get "unescape") (hL.get "str_close")
      (hL.get "has_escape") (hL.get "scan_string") n s₀ hm i

theorem skipOK : L.Scan.Skip.SkipOK p b := fun n s₀ hm i =>
  L.Scan.Skip.skipValue_spec p b hb (hL.get "utf8_char") (hL.get "utf8_valid") (hL.get "byte_in")
    (hL.get "hex_val") (hL.get "hex4") (hL.get "u_next") (hL.get "unescape") (hL.get "str_close")
    (hL.get "has_escape") (hL.get "scan_string") (hL.get "skip_ws") (hL.get "skip_digits")
    (hL.get "number_end") (hL.get "match_lit") (hL.get "skip_value") (hL.get "skip_array_rest")
    (hL.get "skip_elements") (hL.get "skip_after_element") (hL.get "skip_object_rest")
    (hL.get "skip_members") (hL.get "skip_after_member") n s₀ hm i

end L.Scan.SlowOK
