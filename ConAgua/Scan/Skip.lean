module

meta import ConAgua.L.Semantics
meta import ConAgua.Layout
meta import ConAgua.Scan.Str
meta import ConAgua.Scan.Lit
meta import ConAgua.Scan.Leaves
public import ConAgua.Scan.Lit
public import ConAgua.Scan.Str
import ConAgua.Census.Attr
import ConAgua.L.GrindAttr
import ConAgua.L.VcSubst
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import Std.WP.Tactic
import Std.WP.Triple.SpecLemmas
import ConAgua.Front.Preserve
import all ConAgua.Scan.Leaves

@[expose] public section

/-!
# The JSON skippers of the `meta` header (`scan_scanner.rs` `skip_value` … `skip_after_member`)

con-leche checks the value of the `meta` header line to be a JSON value and skips it, with seven
mutually recursive functions, one per production of JSON's grammar (`skipValue`, `skipArrayRest`,
`skipElements`, `skipAfterElement`, `skipObjectRest`, `skipMembers`, `skipAfterMember`). Each L
function here is one of them: it takes the position and returns the position after what it read,
`0` when it is not there. A string is read by `scan_string`: every failure, a string that is no
`String` (`IsBad`) included, is `0` here, as con-leche's `.err _ => 0`. The literals `null`,
`true`, `false` are matched by `match_lit` against `LITS` (`ConAgua.Scan.Lit`); con-leche's
`i < k ∧ i < size` guards (its termination argument) are kept.

The models (`skipValueN` …) compute with words, as the L code does; they are one `mutual` block,
terminating by con-leche's measure (`5 * (b.size - i) + rank`, the rank ordering the calls at one
position). `skip_specs` proves the seven specs together, by induction on the fuel.
`ConAgua.Scan.SkipLink` relates `skipValueN` to con-leche's `skipValue`.
-/

set_option experimental.vcgen true

open Std.WP
open scoped Lean.Order

namespace L.Scan.Skip

open L.Scan.Utf8 (byteW)
open L.Scan.Leaves (skipWsN numberEndN)
open L.Scan.Lit (matchLitN LITS)
open L.Scan.Str (scanStringN)

/-! ## The L code -/

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1019-1040 ConLeche.Frontend.skipValue -/
@[no_expose, l_impl ConLeche.Frontend.skipValue]
def skipValue : FunDecl := lfn (i) locals (c, e, m) {
  if len(IN.u8) <= i { return 0 };
  c := IN.u8[i];
  if c == 34 {
    e := call scan_string(i);
    if 18446744073709551613 <= e { return 0 };
    return e
  };
  if c == 91 { e := call skip_array_rest(i + 1); return e };
  if c == 123 { e := call skip_object_rest(i + 1); return e };
  if c == 110 {
    m := call match_lit(i + 1, 10, 3);
    if m != 0 { return i + 4 };
    return 0
  };
  if c == 116 {
    m := call match_lit(i + 1, 1, 3);
    if m != 0 { return i + 4 };
    return 0
  };
  if c == 102 {
    m := call match_lit(i + 1, 5, 4);
    if m != 0 { return i + 5 };
    return 0
  };
  e := call number_end(i);
  if e == i { return 0 };
  return e
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1042-1049 ConLeche.Frontend.skipArrayRest -/
@[no_expose, l_impl ConLeche.Frontend.skipArrayRest]
def skipArrayRest : FunDecl := lfn (i) locals (j, e) {
  j := call skip_ws(i);
  if j < len(IN.u8) && IN.u8[j] == 93 { return j + 1 };
  if i <= j {
    e := call skip_elements(j);
    return e
  };
  return 0
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1051-1059 ConLeche.Frontend.skipElements -/
@[no_expose, l_impl ConLeche.Frontend.skipElements]
def skipElements : FunDecl := lfn (i) locals (e) {
  e := call skip_value(i);
  if e == 0 { return 0 };
  if i < e && i < len(IN.u8) {
    e := call skip_after_element(e);
    return e
  };
  return 0
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1061-1071 ConLeche.Frontend.skipAfterElement -/
@[no_expose, l_impl ConLeche.Frontend.skipAfterElement]
def skipAfterElement : FunDecl := lfn (i) locals (j, k) {
  j := call skip_ws(i);
  if j < len(IN.u8) && IN.u8[j] == 44 {
    k := call skip_ws(j + 1);
    if i < k && i < len(IN.u8) {
      k := call skip_elements(k);
      return k
    };
    return 0
  };
  if j < len(IN.u8) && IN.u8[j] == 93 { return j + 1 };
  return 0
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1073-1080 ConLeche.Frontend.skipObjectRest -/
@[no_expose, l_impl ConLeche.Frontend.skipObjectRest]
def skipObjectRest : FunDecl := lfn (i) locals (j, e) {
  j := call skip_ws(i);
  if j < len(IN.u8) && IN.u8[j] == 125 { return j + 1 };
  if i <= j {
    e := call skip_members(j);
    return e
  };
  return 0
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1082-1101 ConLeche.Frontend.skipMembers -/
@[no_expose, l_impl ConLeche.Frontend.skipMembers]
def skipMembers : FunDecl := lfn (i) locals (e, j, k) {
  if len(IN.u8) <= i { return 0 };
  if IN.u8[i] != 34 { return 0 };
  e := call scan_string(i);
  if e == 0 { return 0 };
  if 18446744073709551613 <= e { return 0 };
  j := call skip_ws(e);
  if j < len(IN.u8) && IN.u8[j] == 58 {
    k := call skip_ws(j + 1);
    if i < k && i < len(IN.u8) {
      e := call skip_value(k);
      if e == 0 { return 0 };
      if i < e && i < len(IN.u8) {
        e := call skip_after_member(e);
        return e
      };
      return 0
    };
    return 0
  };
  return 0
}

/-- con-leche: ConLeche/Frontend/Scan/Scanner.lean:1103-1113 ConLeche.Frontend.skipAfterMember -/
@[no_expose, l_impl ConLeche.Frontend.skipAfterMember]
def skipAfterMember : FunDecl := lfn (i) locals (j, k) {
  j := call skip_ws(i);
  if j < len(IN.u8) && IN.u8[j] == 44 {
    k := call skip_ws(j + 1);
    if i < k && i < len(IN.u8) {
      k := call skip_members(k);
      return k
    };
    return 0
  };
  if j < len(IN.u8) && IN.u8[j] == 125 { return j + 1 };
  return 0
}

/-! ## The models -/

/-- A step to `i + 1` from a position inside the array does not wrap. -/
theorem toNat_succ_of_lt {b : Array UInt8} {i : Word} (h : i < UInt64.ofNat b.size) :
    (i + 1).toNat = i.toNat + 1 ∧ i.toNat < b.size :=
  ⟨L.Scan.toNat_add_one_of_lt_ofNat h, L.Scan.lt_of_lt_ofNat h⟩

/-- `skip_ws(i)` as a word (`skipWsN` is the model with `Nat` positions). -/
def wsW (b : Array UInt8) (i : Word) : Word := UInt64.ofNat (skipWsN b i.toNat)

/-- The byte at `j` is `c`, inside the array (con-leche's `byteAt b j == c`, for `c ≠ 0`). -/
def ByteIs (b : Array UInt8) (j c : Word) : Prop := j < UInt64.ofNat b.size ∧ byteW b j = c

instance (b : Array UInt8) (j c : Word) : Decidable (ByteIs b j c) :=
  inferInstanceAs (Decidable (_ ∧ _))

mutual

/-- con-leche's `skipValue`, with word positions. -/
def skipValueN (b : Array UInt8) (i : Word) : Word :=
  if _h : i < UInt64.ofNat b.size then
    if byteW b i = 34 then
      if IsBad (scanStringN b i) then 0 else scanStringN b i
    else if byteW b i = 91 then skipArrayRestN b (i + 1)
    else if byteW b i = 123 then skipObjectRestN b (i + 1)
    else if byteW b i = 110 then (if matchLitN b (i + 1).toNat LITS 10 3 0 then i + 4 else 0)
    else if byteW b i = 116 then (if matchLitN b (i + 1).toNat LITS 1 3 0 then i + 4 else 0)
    else if byteW b i = 102 then (if matchLitN b (i + 1).toNat LITS 5 4 0 then i + 5 else 0)
    else if UInt64.ofNat (numberEndN b i.toNat) = i then 0 else UInt64.ofNat (numberEndN b i.toNat)
  else 0
termination_by 5 * (b.size - i.toNat) + 2
decreasing_by all_goals (have := toNat_succ_of_lt _h; omega)

/-- con-leche's `skipArrayRest`. -/
def skipArrayRestN (b : Array UInt8) (i : Word) : Word :=
  if ByteIs b (wsW b i) 93 then wsW b i + 1
  else if _h : i ≤ wsW b i then skipElementsN b (wsW b i) else 0
termination_by 5 * (b.size - i.toNat) + 4
decreasing_by have := UInt64.le_iff_toNat_le.mp _h; omega

/-- con-leche's `skipElements`. -/
def skipElementsN (b : Array UInt8) (i : Word) : Word :=
  if skipValueN b i = 0 then 0
  else if _h : i < skipValueN b i ∧ i < UInt64.ofNat b.size then skipAfterElementN b (skipValueN b i)
  else 0
termination_by 5 * (b.size - i.toNat) + 3
decreasing_by
  all_goals first
    | omega
    | (have := UInt64.lt_iff_toNat_lt.mp _h.1; have := toNat_succ_of_lt _h.2; omega)

/-- con-leche's `skipAfterElement`. -/
def skipAfterElementN (b : Array UInt8) (i : Word) : Word :=
  if ByteIs b (wsW b i) 44 then
    if _h : i < wsW b (wsW b i + 1) ∧ i < UInt64.ofNat b.size then skipElementsN b (wsW b (wsW b i + 1))
    else 0
  else if ByteIs b (wsW b i) 93 then wsW b i + 1
  else 0
termination_by 5 * (b.size - i.toNat)
decreasing_by have := UInt64.lt_iff_toNat_lt.mp _h.1; have := toNat_succ_of_lt _h.2; omega

/-- con-leche's `skipObjectRest`. -/
def skipObjectRestN (b : Array UInt8) (i : Word) : Word :=
  if ByteIs b (wsW b i) 125 then wsW b i + 1
  else if _h : i ≤ wsW b i then skipMembersN b (wsW b i) else 0
termination_by 5 * (b.size - i.toNat) + 4
decreasing_by have := UInt64.le_iff_toNat_le.mp _h; omega

/-- con-leche's `skipMembers`: the key ends at `scanStringN b i`, the value starts at
`wsW b (wsW b (scanStringN b i) + 1)`. -/
def skipMembersN (b : Array UInt8) (i : Word) : Word :=
  if ByteIs b i 34 then
    if scanStringN b i = 0 ∨ IsBad (scanStringN b i) then 0
    else if ByteIs b (wsW b (scanStringN b i)) 58 then
      if _h₁ : i < wsW b (wsW b (scanStringN b i) + 1) ∧ i < UInt64.ofNat b.size then
        if skipValueN b (wsW b (wsW b (scanStringN b i) + 1)) = 0 then 0
        else if _h : i < skipValueN b (wsW b (wsW b (scanStringN b i) + 1)) ∧ i < UInt64.ofNat b.size then
          skipAfterMemberN b (skipValueN b (wsW b (wsW b (scanStringN b i) + 1)))
        else 0
      else 0
    else 0
  else 0
termination_by 5 * (b.size - i.toNat) + 3
decreasing_by
  all_goals first
    | (have := UInt64.lt_iff_toNat_lt.mp _h.1; have := toNat_succ_of_lt _h.2; omega)
    | (have := UInt64.lt_iff_toNat_lt.mp _h₁.1; have := toNat_succ_of_lt _h₁.2; omega)

/-- con-leche's `skipAfterMember`. -/
def skipAfterMemberN (b : Array UInt8) (i : Word) : Word :=
  if ByteIs b (wsW b i) 44 then
    if _h : i < wsW b (wsW b i + 1) ∧ i < UInt64.ofNat b.size then skipMembersN b (wsW b (wsW b i + 1))
    else 0
  else if ByteIs b (wsW b i) 125 then wsW b i + 1
  else 0
termination_by 5 * (b.size - i.toNat)
decreasing_by have := UInt64.lt_iff_toNat_lt.mp _h.1; have := toNat_succ_of_lt _h.2; omega

end


/-! ## Specs -/

section specs
variable (p : Prog) (b : Array UInt8) (hb : b.size < 2 ^ 63)

include hb in
/-- `skip_ws` at any position (`L.Scan.Leaves.skipWs_spec` needs `i ≤ b.size`; past the end both
return `i`): the skippers call it after a value whose end they have not bounded. -/
theorem skipWs_spec' (hpw : p.lookup "skip_ws" = some L.Scan.Leaves.skipWs) (n : Nat) (s₀ : St)
    (hm : s₀.mem.arr8 IN = b) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "skip_ws" [i]
    ⦃fun r s' => s' = s₀ ∧ r = [wsW b i]; ⊤⦄ := by
  have hb64 : b.size < 2 ^ 64 := by omega
  by_cases hi : i.toNat ≤ b.size
  · simp only [wsW]; exact L.Scan.Leaves.skipWs_spec p hpw b hb64 n s₀ hm i hi
  · have hw : wsW b i = i := by
      simp only [wsW]; rw [L.Scan.Leaves.skipWsN_end b i.toNat (by omega)]; simp
    rw [hw, invoke_eq _ hpw]
    simp only [callFn, L.Scan.Leaves.skipWs]
    cases n with
    | zero => vcgen [exec] <;> grind
    | succ n =>
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc]
      all_goals (simp_all [Mem.src8, Mem.len8, St.setLoc, Cmp.eval, Locals.init, Sig.retVal, Sig.retOr,
        UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat_of_lt' hb64])
      all_goals omega

/-- The seven skippers' specs at fuel `n`, `f` the L function, `F` its model. -/
def SkipSpec (n : Nat) (f : String) (F : Array UInt8 → Word → Word) : Prop :=
  ∀ (s₀ : St), s₀.mem.arr8 IN = b → ∀ i : Word,
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) f [i]
    ⦃fun r s' => s' = s₀ ∧ r = [F b i]; ⊤⦄

variable
    (hpc : p.lookup "utf8_char" = some L.Scan.Utf8.utf8Char)
    (hpv : p.lookup "utf8_valid" = some L.Scan.Str.utf8Valid)
    (hpb : p.lookup "byte_in" = some L.Scan.Str.byteIn)
    (hph : p.lookup "hex_val" = some L.Scan.Str.hexVal)
    (hp4 : p.lookup "hex4" = some L.Scan.Str.hex4)
    (hpx : p.lookup "u_next" = some L.Scan.Str.uNext)
    (hpu : p.lookup "unescape" = some L.Scan.Str.unescape)
    (hps : p.lookup "str_close" = some L.Examples.strClose)
    (hpe : p.lookup "has_escape" = some L.Scan.Leaves.hasEscape)
    (hpt : p.lookup "scan_string" = some L.Scan.Str.scanString)
    (hpw : p.lookup "skip_ws" = some L.Scan.Leaves.skipWs)
    (hpd : p.lookup "skip_digits" = some L.Scan.Leaves.skipDigits)
    (hpn : p.lookup "number_end" = some L.Scan.Leaves.numberEnd)
    (hpl : p.lookup "match_lit" = some L.Scan.Lit.matchLit)
    (hsv : p.lookup "skip_value" = some skipValue)
    (hsa : p.lookup "skip_array_rest" = some skipArrayRest)
    (hse : p.lookup "skip_elements" = some skipElements)
    (hsae : p.lookup "skip_after_element" = some skipAfterElement)
    (hso : p.lookup "skip_object_rest" = some skipObjectRest)
    (hsm : p.lookup "skip_members" = some skipMembers)
    (hsam : p.lookup "skip_after_member" = some skipAfterMember)
include hb hpc hpv hpb hph hp4 hpx hpu hps hpe hpt hpw hpd hpn hpl hsv hsa hse hsae hso hsm hsam

attribute [local lang_grind] ByteIs IsBad badSurW badHexW

/-- The seven specs together, by induction on the fuel: a call at fuel `n + 1` runs its callees at
fuel `n`. -/
theorem skip_specs (n : Nat) :
    SkipSpec p b n "skip_value" skipValueN ∧ SkipSpec p b n "skip_array_rest" skipArrayRestN ∧
    SkipSpec p b n "skip_elements" skipElementsN ∧
    SkipSpec p b n "skip_after_element" skipAfterElementN ∧
    SkipSpec p b n "skip_object_rest" skipObjectRestN ∧ SkipSpec p b n "skip_members" skipMembersN ∧
    SkipSpec p b n "skip_after_member" skipAfterMemberN := by
  have hb64 : b.size < 2 ^ 64 := by omega
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro s₀ hm i
    · rw [invoke_eq _ hsv]; simp only [callFn, skipValue]; vcgen [exec] <;> grind
    · rw [invoke_eq _ hsa]; simp only [callFn, skipArrayRest]; vcgen [exec] <;> grind
    · rw [invoke_eq _ hse]; simp only [callFn, skipElements]; vcgen [exec] <;> grind
    · rw [invoke_eq _ hsae]; simp only [callFn, skipAfterElement]; vcgen [exec] <;> grind
    · rw [invoke_eq _ hso]; simp only [callFn, skipObjectRest]; vcgen [exec] <;> grind
    · rw [invoke_eq _ hsm]; simp only [callFn, skipMembers]; vcgen [exec] <;> grind
    · rw [invoke_eq _ hsam]; simp only [callFn, skipAfterMember]; vcgen [exec] <;> grind
  | succ n ih =>
    obtain ⟨hv, ha, he, hae, ho, hms, ham⟩ := ih
    unfold SkipSpec at hv ha he hae ho hms ham
    -- the induction hypotheses are `vcgen`'s specs only; `grind` runs without them
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro s₀ hm i
    · rw [invoke_eq _ hsv, skipValueN]; simp only [callFn, skipValue]
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs, ld8,
          L.Scan.Str.scanString_spec p b hb hpc hpv hpb hph hp4 hpx hpu hps hpe hpt n,
          L.Scan.Lit.matchLit_spec p hpl b hb64 n,
          L.Scan.Leaves.numberEnd_spec p hpd hpn b hb64 n, ha, ho] <;> vc_subst <;>
        clear hv ha he hae ho hms ham <;>
        grind only [lang_grind, L.Scan.lt_of_lt_ofNat, L.Scan.toNat_add_one_of_lt_ofNat,
          L.Scan.Lit.LITS_length]
    · rw [invoke_eq _ hsa, skipArrayRestN]; simp only [callFn, skipArrayRest]
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs, ld8,
          skipWs_spec' p b hb hpw n, he] <;> vc_subst <;>
        clear hv ha he hae ho hms ham <;>
        grind only [lang_grind, L.Scan.lt_of_lt_ofNat, L.Scan.toNat_add_one_of_lt_ofNat]
    · rw [invoke_eq _ hse, skipElementsN]; simp only [callFn, skipElements]
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs, ld8, hv, hae] <;> vc_subst <;>
        clear hv ha he hae ho hms ham <;>
        grind only [lang_grind, L.Scan.lt_of_lt_ofNat, L.Scan.toNat_add_one_of_lt_ofNat]
    · rw [invoke_eq _ hsae, skipAfterElementN]; simp only [callFn, skipAfterElement]
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs, ld8,
          skipWs_spec' p b hb hpw n, he] <;> vc_subst <;>
        clear hv ha he hae ho hms ham <;>
        grind only [lang_grind, L.Scan.lt_of_lt_ofNat, L.Scan.toNat_add_one_of_lt_ofNat]
    · rw [invoke_eq _ hso, skipObjectRestN]; simp only [callFn, skipObjectRest]
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs, ld8,
          skipWs_spec' p b hb hpw n, hms] <;> vc_subst <;>
        clear hv ha he hae ho hms ham <;>
        grind only [lang_grind, L.Scan.lt_of_lt_ofNat, L.Scan.toNat_add_one_of_lt_ofNat]
    · rw [invoke_eq _ hsm, skipMembersN]; simp only [callFn, skipMembers]
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs, ld8,
          L.Scan.Str.scanString_spec p b hb hpc hpv hpb hph hp4 hpx hpu hps hpe hpt n,
          skipWs_spec' p b hb hpw n, hv, ham] <;> vc_subst <;>
        clear hv ha he hae ho hms ham <;>
        grind only [lang_grind, L.Scan.lt_of_lt_ofNat, L.Scan.toNat_add_one_of_lt_ofNat]
    · rw [invoke_eq _ hsam, skipAfterMemberN]; simp only [callFn, skipAfterMember]
      vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs, ld8,
          skipWs_spec' p b hb hpw n, hms] <;> vc_subst <;>
        clear hv ha he hae ho hms ham <;>
        grind only [lang_grind, L.Scan.lt_of_lt_ofNat, L.Scan.toNat_add_one_of_lt_ofNat]

@[refines ConLeche.Frontend.skipValue]
theorem skipValue_spec (n : Nat) (s₀ : St) (hm : s₀.mem.arr8 IN = b) (i : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "skip_value" [i]
    ⦃fun r s' => s' = s₀ ∧ r = [skipValueN b i]; ⊤⦄ :=
  (skip_specs p b hb hpc hpv hpb hph hp4 hpx hpu hps hpe hpt hpw hpd hpn hpl hsv hsa hse hsae hso hsm
    hsam n).1 s₀ hm i

/-- `skip_value`'s spec, as the one hypothesis the line scanners' specs take for it and its
call closure. -/
def SkipOK (p : Prog) (b : Array UInt8) : Prop :=
  ∀ (n : Nat) (s₀ : St), s₀.mem.arr8 IN = b → ∀ i : Word,
    ⦃fun s => s = s₀⦄ invoke p (exec p n) "skip_value" [i] ⦃fun r s' => s' = s₀ ∧ r = [skipValueN b i]; ⊤⦄

end specs

/-- The program, as `#eval`-able code. -/
def skipProg : Prog := L.Scan.Str.strProg ++ [("skip_ws", L.Scan.Leaves.skipWs),
  ("skip_digits", L.Scan.Leaves.skipDigits), ("number_end", L.Scan.Leaves.numberEnd),
  ("match_lit", L.Scan.Lit.matchLit), ("skip_value", skipValue), ("skip_array_rest", skipArrayRest),
  ("skip_elements", skipElements), ("skip_after_element", skipAfterElement),
  ("skip_object_rest", skipObjectRest), ("skip_members", skipMembers),
  ("skip_after_member", skipAfterMember)]

/-- `skip_value` from `0` on `s`. -/
def skipRun (s : String) : Option (List Word) :=
  (run skipProg 1000 "skip_value" [0] (Mem.ofBytes [(IN, s.toUTF8.data)])).toOption.map (·.1)

#guard skipRun "{\"a\":[1,-2,{\"b\\\"\":null}],\"c\" : true } x" == some [37]
#guard skipRun "[ ]" == some [3]
#guard skipRun "false," == some [5]
#guard skipRun "-0" == some [2]
#guard skipRun "01" == some [0]
#guard skipRun "[1,]" == some [0]
#guard skipRun "{\"a\" 1}" == some [0]
#guard skipRun "nul" == some [0]
#guard skipRun "\"\\ud800\"" == some [0]

end L.Scan.Skip
