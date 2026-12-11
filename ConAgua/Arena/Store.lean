module

public import ConAgua.L.Notation
public import ConAgua.Arena.Pool
public import ConAgua.Arena.SlotGrowSpec
meta import ConAgua.L.Semantics
meta import ConAgua.Arena.PoolRes
meta import ConAgua.Arena.SlotGrow
meta import ConAgua.Arena.ConsLib
public import ConAgua.Arena.PoolRes
public import ConAgua.Arena.ConsLibSpec
import ConAgua.Census.Attr
import ConAgua.Arena.GrindAttr
import ConAgua.L.GrindAttr
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import Std.WP.Tactic
import Std.WP.Triple.SpecLemmas
import ConAgua.L.For
import ConAgua.Front.Preserve
import ConAgua.L.WordOff
import ConAgua.L.VcSubst

@[expose] public section

/-!
# The `lit` node store in L: records, derived hashes, an open-addressing cons table

con-ron's arena keeps every expression constructor in its own `Tbl` (`Arena/Store.lean:64`): an
array of node records, a parallel array of derived words, and a cons table
`Std.HashMap record handle`, in two tiers (persistent and scratch). This file is the L
representation of the `lit` constructor's tables, restricted to what `intern_lit` needs:

* **Records.** Word array `REC` (one per tier: `REC⟨t⟩`), four words per node: kind (`0` = `natVal`, `1` = `strVal`, `2` = `byteArrayVal`),
  limb-pool offset, length, and the hash of the limbs (the derived word of the L table; the
  arena's own derived word, `derOfLit`, goes through Lean's opaque `mixHash` and is not
  represented). The two tiers are interleaved: node `i` of tier `t` is at
  `REC⟨t⟩[4 i .. 4 i + 3]`. The node count of tier `t` is `CTL[2 + t]`.
* **Cons table.** Word array `SLOT`, one table per tier (the cons-table library's layout,
  `ConsLib.lean`): slot `j` is a value word, `0` (free) or `i + 1` (node `i`), and a key word
  (here the hash). Linear probing from the home slot `mulhi(mix h, n)` with wrap-around, as
  con-ron's `HashMap2` (`ron/hashmap2.rs`): the multiply-xor finaliser is `home_index`'s, the
  range reduction is a multiply-high instead of a mask, so `n` need not be a power of two.
  No deletion, so no tombstones.
* **Scratch flag.** `CTL[1] ≠ 0` iff the scratch tier is open.

The functions: `lit_hash(o, l)` (con-ron's `nat::hash64`, FNV-1a over the limbs),
`limbs_eq(a, b, l)`, `lit_match(t, i, o, l, h)` (does node `i` of tier `t` hold the slice
`(o, l)` with hash `h`), `lit_find(t, o, l, h)` (the probe), `lit_push(t, o, l, h, j)` (append
a node, register it at slot `j`) and `intern_lit(o, l)` (`internE (.lit (.natVal n))`).

Every spec here is about L memory only, against models that compute with words exactly as the
L code does (`eqW`, `matchW`, `probeW`). What those models mean for the arena's tables is
`ConAgua/Arena/LitRefine.lean`.
-/

set_option experimental.vcgen true

open Std.WP
open scoped Lean.Order

namespace L.Arena

/-! ## `lit_hash(o, l)`: FNV-1a over the limbs of a slice -/

/-- The model: the hash of the first `k` limbs of the slice at `o`. -/
def hashN (p : Array Word) (o : Nat) : Nat → Word
  | 0 => fnvBasis
  | k + 1 => (hashN p o k ^^^ (p[o + k]?.getD 0)) * fnvPrime

@[arena_grind =] theorem hashN_zero (p : Array Word) (o : Nat) : hashN p o 0 = fnvBasis := rfl

theorem hashN_succ (p : Array Word) (o k k' j : Nat) (hk : k' = k + 1) (hj : j = o + k)
    (h : j < p.size) : hashN p o k' = (hashN p o k ^^^ p[j]) * fnvPrime := by
  subst hk hj; simp [hashN, h]
grind_pattern [arena_grind] hashN_succ => hashN p o k', hashN p o k, p[j]

/-- The hash of `k` limbs from pool position `a` on, starting from the hash `h`. -/
def hashFrom (p : Array Word) (a : Nat) (h : Word) : Nat → Word
  | 0 => h
  | k + 1 => hashFrom p (a + 1) ((h ^^^ (p[a]?.getD 0)) * fnvPrime) k

theorem hashFrom_snoc (p : Array Word) (a : Nat) (h : Word) (k : Nat) :
    hashFrom p a h (k + 1) = (hashFrom p a h k ^^^ (p[a + k]?.getD 0)) * fnvPrime := by
  induction k generalizing a h with
  | zero => rfl
  | succ k ih => rw [hashFrom, ih, hashFrom, show a + 1 + k = a + (k + 1) by omega]

theorem hashN_hashFrom (p : Array Word) (o k : Nat) : hashN p o k = hashFrom p o fnvBasis k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [hashN, hashFrom_snoc, ih]

/-- A tier's word at index `i` is the pool's word at position `t · 2^40 + i`. -/
theorem tpool_tier (m : Mem) (t : Word) (i : Nat) (ht : t.toNat < 2 ^ 24) (hi : i < 2 ^ 40) :
    (tpool m)[t.toNat * 2 ^ 40 + i]?.getD 0 = (m.arr64 (tierA POOL t)).getD i 0 := by
  have hw : (UInt64.ofNat (t.toNat * 2 ^ 40 + i)).toNat = t.toNat * 2 ^ 40 + i := by
    rw [UInt64.toNat_ofNat_of_lt' (by rw [show UInt64.size = 2 ^ 64 from rfl]; omega)]
  rw [← hw, tpool_getD, prd]
  have h1 : UInt64.ofNat (t.toNat * 2 ^ 40 + i) >>> 40 = t := by
    apply UInt64.toNat_inj.mp; rw [tag_tier_toNat, hw]; omega
  have h2 : (UInt64.ofNat (t.toNat * 2 ^ 40 + i) &&& 1099511627775).toNat = i := by
    rw [tag_idx_toNat, hw]; omega
  rw [h1, h2, Array.getD_eq_getD_getElem?]

/-- One round of `hashLoop8`, in the shape of its verification condition. -/
theorem hash_round8 (m : Mem) (t x l h H : Word) (ht : t.toNat < 2 ^ 24)
    (hx : x.toNat + l.toNat ≤ 2 ^ 40) (h8 : 8 ≤ l)
    (hH : H = hashFrom (tpool m) (t.toNat * 2 ^ 40 + x.toNat) h l.toNat) :
    let A := m.arr64 (tierA POOL t)
    H = hashFrom (tpool m) (t.toNat * 2 ^ 40 + (x + 8).toNat)
      (((((((((h ^^^ A.getD x.toNat 0) * fnvPrime ^^^ A.getD (x + 1).toNat 0) * fnvPrime ^^^
        A.getD (x + 2).toNat 0) * fnvPrime ^^^ A.getD (x + 3).toNat 0) * fnvPrime ^^^
        A.getD (x + 4).toNat 0) * fnvPrime ^^^ A.getD (x + 5).toNat 0) * fnvPrime ^^^
        A.getD (x + 6).toNat 0) * fnvPrime ^^^ A.getD (x + 7).toNat 0) * fnvPrime) (l - 8).toNat := by
  intro A
  have h8' : 8 ≤ l.toNat := UInt64.le_iff_toNat_le.mp h8
  have e : ∀ k : Word, k.toNat ≤ 8 → (x + k).toNat = x.toNat + k.toNat := fun k hk => by
    rw [UInt64.toNat_add]; apply Nat.mod_eq_of_lt; omega
  have hl : (l - 8).toNat = l.toNat - 8 := by
    rw [UInt64.toNat_sub_of_le _ _ h8]; rfl
  rw [hH, hl, show l.toNat = l.toNat - 8 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by omega]
  simp only [hashFrom, Nat.add_assoc, Nat.reduceAdd]
  rw [tpool_tier m t _ ht (by omega), tpool_tier m t _ ht (by omega), tpool_tier m t _ ht (by omega),
    tpool_tier m t _ ht (by omega), tpool_tier m t _ ht (by omega), tpool_tier m t _ ht (by omega),
    tpool_tier m t _ ht (by omega), tpool_tier m t _ ht (by omega)]
  rw [e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide), e 5 (by decide),
    e 6 (by decide), e 7 (by decide), e 8 (by decide)]
  rfl

/-- Eight limbs per round while at least eight are left (`x` and `l` move on). -/
def hashLoop8 : Stmt := lblk (o, l, i, h, t, x, q) {
  while 8 <= l {
    h := (h ^ POOL⟨t⟩[x]) * q;
    h := (h ^ POOL⟨t⟩[x + 1]) * q;
    h := (h ^ POOL⟨t⟩[x + 2]) * q;
    h := (h ^ POOL⟨t⟩[x + 3]) * q;
    h := (h ^ POOL⟨t⟩[x + 4]) * q;
    h := (h ^ POOL⟨t⟩[x + 5]) * q;
    h := (h ^ POOL⟨t⟩[x + 6]) * q;
    h := (h ^ POOL⟨t⟩[x + 7]) * q;
    x += 8;
    l -= 8
  }
}

/-- The last up to seven limbs. -/
def hashTail : Stmt := lblk (o, l, i, h, t, x, q) {
  for i < l { h := (h ^ POOL⟨t⟩[x + i]) * q }
}

/-- The slice resolved (`sliceRes`), then the limbs eight at a time, then the rest. Its size (more
than the inliner's 80 nodes, `L/Inline.lean`) keeps it a function of its own, which the
compiler compiles as a leaf with its locals in registers.
con-ron: none — the open-addressing table's own key hash/compare (the twin's `Std.HashMap`) -/
@[no_expose] def litHash : FunDecl := lfn (o, l) locals (i, h, t, x, q) {
  h := ⟪fnvBasis⟫;
  ⟪sliceRes 0 1 4 5⟫;
  q := ⟪fnvPrime⟫;
  ⟪hashLoop8⟫;
  ⟪hashTail⟫;
  return h
}

section hash
variable (p : Prog)

/-- The loops' invariant: what is left to hash is `l` limbs from `t · 2^40 + x` (`+ i` in the
tail), and hashing them from `h` gives `H`. -/
def HashInv (H : Word) (s : St) : Prop :=
  (s.loc 4).toNat < 2 ^ 24 ∧ (s.loc 5).toNat + (s.loc 1).toNat ≤ 2 ^ 40 ∧ s.loc 6 = fnvPrime ∧
  (s.loc 2).toNat ≤ (s.loc 1).toNat ∧
  H = hashFrom (tpool s.mem) ((s.loc 4).toNat * 2 ^ 40 + (s.loc 5).toNat + (s.loc 2).toNat)
    (s.loc 3) ((s.loc 1).toNat - (s.loc 2).toNat)

theorem hashLoop8_spec (H : Word) (n : Nat) (s₀ : St) (h : HashInv H s₀) (hi : s₀.loc 2 = 0) :
    ⦃fun s => s = s₀⦄ exec p n hashLoop8
    ⦃fun r s' => r = .normal ∧ s'.mem = s₀.mem ∧ s'.loc 2 = 0 ∧ HashInv H s'; ⊤⦄ := by
  induction n generalizing s₀ with
  | zero => vcgen [exec] <;> grind
  | succ n ih =>
    rw [exec, step_while (w := hashLoop8) rfl]
    vcgen [step, L.evalE_spec, L.evalC_spec, setLoc, setLocs, ih] <;> vc_subst
    all_goals clear ih
    all_goals (try simp only [HashInv] at *)
    all_goals (try subst_vars)
    all_goals (try dsimp only at *)
    all_goals (try simp only [St.setLoc_loc, L.St.setLoc_mem, Cmp.eval, BinOp.eval,
      Nat.reduceEqDiff, reduceIte, Expr.pval, Cond.pval, rd64] at *)
    all_goals (obtain ⟨h1, h2, h3, h4, h5⟩ := h)
    all_goals (simp only [hi, UInt64.toNat_zero, Nat.add_zero, Nat.sub_zero] at h2 h4 h5 ⊢)
    all_goals (try exact ⟨h1, h2, h3, Nat.zero_le _, h5⟩)
    all_goals (try assumption)
    all_goals
      have h8 : (8 : Word) ≤ _ := of_decide_eq_true ‹decide ((8 : Word) ≤ _) = true›
      refine ⟨h1, ?_, h3, Nat.zero_le _, ?_⟩
      · have := UInt64.le_iff_toNat_le.mp h8
        rw [UInt64.toNat_sub_of_le _ _ h8, UInt64.toNat_add]
        simp only [UInt64.reduceToNat] at this ⊢; omega
      · rw [h3]; exact hash_round8 _ _ _ _ _ _ h1 h2 h8 h5

/-- One step of the tail loop, in the shape of its verification condition. -/
theorem hash_step1 (m : Mem) (t x i l h H : Word) (ht : t.toNat < 2 ^ 24)
    (hx : x.toNat + l.toNat ≤ 2 ^ 40) (hi : i < l)
    (hH : H = hashFrom (tpool m) (t.toNat * 2 ^ 40 + x.toNat + i.toNat) h (l.toNat - i.toNat)) :
    H = hashFrom (tpool m) (t.toNat * 2 ^ 40 + x.toNat + (i + 1).toNat)
      ((h ^^^ (m.arr64 (tierA POOL t)).getD (x + i).toNat 0) * fnvPrime) (l.toNat - (i + 1).toNat) := by
  have hi' := UInt64.lt_iff_toNat_lt.mp hi
  have e1 : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
  have e2 : (x + i).toNat = x.toNat + i.toNat := by rw [UInt64.toNat_add]; omega
  have e3 : l.toNat - i.toNat = l.toNat - (i.toNat + 1) + 1 := by omega
  rw [hH, e1, e2, e3]
  simp only [hashFrom]
  rw [Nat.add_assoc _ x.toNat, tpool_tier m t _ ht (by omega), ← Nat.add_assoc, ← Nat.add_assoc]

theorem hashTail_spec (H : Word) (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ HashInv H s⦄ exec p n hashTail
    ⦃fun r s' => r = .normal ∧ s'.mem = s₀.mem ∧ s'.loc 3 = H; ⊤⦄ :=
  Triple.forUp_pre rfl (fun s => s.mem = s₀.mem ∧ HashInv H s) (fun h => ⟨rfl, h⟩)
    (fun s ⟨hm, _, _, _, h4, h5⟩ hn => by
      have : (s.loc 2).toNat = (s.loc 1).toNat := by
        have := (not_congr UInt64.lt_iff_toNat_lt).mp hn; omega
      refine ⟨rfl, hm, ?_⟩
      rw [h5, this, Nat.sub_self, hashFrom])
    (fun k s₁ => by
      vcgen [step, L.evalE_spec, L.evalC_spec, setLoc] <;> vc_subst
      all_goals (try simp only [HashInv] at *)
      all_goals (try subst_vars)
      all_goals (try simp only [St.setLoc_loc, L.St.setLoc_mem, BinOp.eval,
        Nat.reduceEqDiff, reduceIte, Expr.pval, rd64, LoopPost_normal] at *)
      obtain ⟨h1, h2, h3, h4, h5⟩ := ‹_ ∧ _›
      have hm : s₁.mem = s₀.mem := ‹_›
      have hlt : s₁.loc 2 < s₁.loc 1 := ‹_›
      have := UInt64.lt_iff_toNat_lt.mp hlt
      refine ⟨hm, h1, h2, h3, ?_, ?_⟩
      · rw [UInt64.toNat_add]; simp only [UInt64.reduceToNat]; omega
      · rw [h3]; exact hash_step1 _ _ _ _ _ _ _ h1 h2 hlt h5) n

theorem hashLoop8_step_spec (H : Word) (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ HashInv H s ∧ s.loc 2 = 0⦄ step p (exec p n) hashLoop8
    ⦃fun r s' => r = .normal ∧ s'.mem = s₀.mem ∧ s'.loc 2 = 0 ∧ HashInv H s'; ⊤⦄ :=
  ⟨fun s ⟨hs, h, hi⟩ => (Triple.step_exec (hashLoop8_spec p H (n + 1) s₀ (hs ▸ h) (hs ▸ hi))).le_wp s hs⟩

theorem hashTail_step_spec (H : Word) (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ HashInv H s⦄ step p (exec p n) hashTail
    ⦃fun r s' => r = .normal ∧ s'.mem = s₀.mem ∧ s'.loc 3 = H; ⊤⦄ :=
  Triple.step_exec (hashTail_spec p H (n + 1) s₀)

/-- The loops' start: the slice resolved, nothing hashed yet. -/
theorem hash_start (m : Mem) (o l : Word) :
    (o >>> 40).toNat < 2 ^ 24 ∧ hashN (tpool m) o.toNat l.toNat =
      hashFrom (tpool m) ((o >>> 40).toNat * 2 ^ 40 + (o &&& 1099511627775).toNat + 0) fnvBasis
        (l.toNat - 0) := by
  rw [tag_tier_toNat, tag_idx_toNat, hashN_hashFrom]
  have := o.toNat_lt
  refine ⟨by omega, ?_⟩
  congr 1; omega

/-- (The slice's bounds `_hs`, `_hb` are not needed: `sliceRes` checks that the slice lies in one
tier.) -/
theorem litHash_spec (hp : p.lookup "lit_hash" = some litHash) (n : Nat) (s₀ : St) (o l : Word)
    (_hs : pcap s₀.mem < 2 ^ 64) (_hb : o.toNat + l.toNat ≤ pcap s₀.mem) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "lit_hash" [o, l]
    ⦃fun r s' => s' = s₀ ∧ r.headD 0 = hashN (tpool s₀.mem) o.toNat l.toNat; ⊤⦄ := by
  rw [invoke_eq _ hp]
  simp only [callFn, litHash]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    vcgen [exec, step, evalE, evalArgs, setLoc, sliceRes_spec p _ 0 1 4 5 (by decide) (by decide)
      (by decide), hashLoop8_step_spec p (hashN (tpool s₀.mem) o.toNat l.toNat) n,
      hashTail_step_spec p (hashN (tpool s₀.mem) o.toNat l.toNat) n] <;> vc_subst
    all_goals (try simp only [HashInv] at *)
    all_goals (try subst_vars)
    all_goals (try simp only [St.setLoc_loc, L.St.setLoc_mem, L.Locals.init_nil, Locals.init_cons_zero,
      Locals.init_cons_succ, Sig.retVal, Sig.retOr, Nat.reduceEqDiff, reduceIte, UInt64.toNat_zero] at *)
    · obtain ⟨h1, h2⟩ := hash_start s₀.mem o l
      exact ⟨h1, ‹_ ≤ 2 ^ 40›, trivial, Nat.zero_le _, h2⟩
    · assumption
    · rename_i h2 _ _ _ _ _ _ _ h1; rw [h2, h1]
    · exact ‹St.loc _ 3 = _›

end hash

/-! ## `limbs_eq(a, b, l)`: are the slices `(a, l)` and `(b, l)` equal limb for limb

The model `eqW` indexes the pool with word arithmetic, exactly as the L code does, so the spec
needs no bound: a read past the pool is an L error, and on success the indices did not wrap
into the pool unless the model says so too. `eqW_iff` (`LitRefine`) turns it into a statement
about `Nat` positions. -/

def eqW (p : Array Word) (a b l i : Word) : Bool :=
  if i < l then
    if p[(a + i).toNat]?.getD 0 = p[(b + i).toNat]?.getD 0 then eqW p a b l (i + 1) else false
  else true
termination_by l.toNat - i.toNat
decreasing_by
  have : i.toNat < l.toNat := by simpa [UInt64.lt_iff_toNat_lt] using ‹i < l›
  have := l.toNat_lt
  have : (i + 1).toNat = i.toNat + 1 := by
    rw [UInt64.toNat_add]; simp; omega
  omega

theorem eqW_end (p : Array Word) (a b l i : Word) (h : ¬ i < l) : eqW p a b l i = true := by
  rw [eqW]; simp [h]

theorem eqW_ne (p : Array Word) (a b l i : Word) (ja jb : Nat) (hi : i < l) (hja : ja = (a + i).toNat)
    (hjb : jb = (b + i).toNat) (ha : ja < p.size) (hb : jb < p.size) (hne : p[ja] ≠ p[jb]) :
    eqW p a b l i = false := by
  subst hja hjb
  rw [eqW]; simp only [hi, ↓reduceIte]; rw [getElem?_pos p _ ha, getElem?_pos p _ hb, Option.getD_some,
    Option.getD_some]
  simp only [hne, ↓reduceIte]

theorem eqW_eq (p : Array Word) (a b l i i' : Word) (ja jb : Nat) (hi : i < l) (hi' : i' = i + 1)
    (hja : ja = (a + i).toNat) (hjb : jb = (b + i).toNat) (ha : ja < p.size) (hb : jb < p.size)
    (he : p[ja] = p[jb]) : eqW p a b l i = eqW p a b l i' := by
  subst hja hjb hi'
  rw [eqW]; simp only [hi, ↓reduceIte]; rw [getElem?_pos p _ ha, getElem?_pos p _ hb, Option.getD_some,
    Option.getD_some]
  simp only [he, ↓reduceIte]

grind_pattern [arena_grind] eqW_end => eqW p a b l i
grind_pattern [arena_grind] eqW_ne => eqW p a b l i, p[ja], p[jb]
grind_pattern [arena_grind] eqW_eq => eqW p a b l i, p[ja], p[jb], eqW p a b l i'

/-! `limbs_eq` reads the pool through tagged addresses (`POOL⦃a + i⦄`); its model compares the
total pool view `tpool m` (`Pool.lean`), whose word `x` is the tagged read `prd m x`, so that the spec
needs no bound on the record's slice. -/

theorem eqWv_ne (m : Mem) (a b l i : Word) (hi : i < l) (hne : prd m (a + i) ≠ prd m (b + i)) :
    eqW (tpool m) a b l i = false := by
  rw [eqW]; simp only [hi, ↓reduceIte, L.Arena.tpool_getD, hne]

theorem eqWv_eq (m : Mem) (a b l i i' : Word) (hi : i < l) (hi' : i' = i + 1)
    (he : prd m (a + i) = prd m (b + i)) : eqW (tpool m) a b l i = eqW (tpool m) a b l i' := by
  subst hi'
  rw [eqW]; simp only [hi, ↓reduceIte, L.Arena.tpool_getD, he]

grind_pattern [arena_grind] eqWv_ne => eqW (tpool m) a b l i, prd m (a + i), prd m (b + i)
grind_pattern [arena_grind] eqWv_eq => eqW (tpool m) a b l i, prd m (a + i), prd m (b + i), eqW (tpool m) a b l i'

/-- The loop over two resolved slices (`sliceRes`): `POOL⟨ta⟩[xa + i]` is limb `i` of `(a, l)`. -/
def eqLoop : Stmt := lblk (a, b, l, i, ta, xa, tb, xb) {
  for i < l { if POOL⟨ta⟩[xa + i] != POOL⟨tb⟩[xb + i] { return 0 } }
}

/-- con-ron: none — the open-addressing table's own key hash/compare (the twin's `Std.HashMap`) -/
@[no_expose] def limbsEq : FunDecl := lfn (a, b, l) locals (i, ta, xa, tb, xb) {
  ⟪sliceRes 0 2 4 5⟫;
  ⟪sliceRes 1 2 6 7⟫;
  ⟪eqLoop⟫;
  return 1
}

section eq
variable (p : Prog) (hp : p.lookup "limbs_eq" = some limbsEq)

/-- The loop's precondition: both slices resolved (`sliceRes_spec`). -/
def EqRes (s : St) : Prop :=
  s.loc 4 = s.loc 0 >>> 40 ∧ s.loc 5 = s.loc 0 &&& 1099511627775 ∧
  s.loc 6 = s.loc 1 >>> 40 ∧ s.loc 7 = s.loc 1 &&& 1099511627775 ∧
  (s.loc 0 &&& 1099511627775).toNat + (s.loc 2).toNat ≤ 2 ^ 40 ∧
  (s.loc 1 &&& 1099511627775).toNat + (s.loc 2).toNat ≤ 2 ^ 40

theorem eqLoop_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ EqRes s⦄
    exec p n eqLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [1] = [if eqW (tpool s₀.mem) (s₀.loc 0) (s₀.loc 1) (s₀.loc 2) (s₀.loc 3)
        then 1 else 0]; ⊤⦄ :=
  Triple.forUp_pre rfl (fun s => s.mem = s₀.mem ∧ s.loc 0 = s₀.loc 0 ∧ s.loc 1 = s₀.loc 1 ∧
      s.loc 2 = s₀.loc 2 ∧ EqRes s ∧ eqW (tpool s₀.mem) (s₀.loc 0) (s₀.loc 1) (s₀.loc 2) (s.loc 3) =
        eqW (tpool s₀.mem) (s₀.loc 0) (s₀.loc 1) (s₀.loc 2) (s₀.loc 3))
    (fun h => ⟨rfl, rfl, rfl, rfl, h, rfl⟩) (by grind [eqW_end, Sig.retOr]) (fun k s₁ => by
      sym only [lang_grind, arena_grind] =>
        vcgen [step, evalE, evalC, evalArgs, setLoc, ld64] <;> finish [EqRes, LoopPost]) n

theorem eqLoop_step_spec (n : Nat) (s₀ : St) :
    ⦃fun s => s = s₀ ∧ EqRes s⦄
    step p (exec p n) eqLoop
    ⦃fun r s' => s'.mem = s₀.mem ∧ r ≠ .brk ∧
      r.retOr [1] = [if eqW (tpool s₀.mem) (s₀.loc 0) (s₀.loc 1) (s₀.loc 2) (s₀.loc 3)
        then 1 else 0]; ⊤⦄ :=
  Triple.step_exec (eqLoop_spec p (n + 1) s₀)

include hp in
theorem limbsEq_spec (n : Nat) (s₀ : St) (a b l : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "limbs_eq" [a, b, l]
    ⦃fun r s' => s' = s₀ ∧ r = [if eqW (tpool s₀.mem) a b l 0 then 1 else 0]; ⊤⦄ := by
  rw [invoke_eq _ hp]
  simp only [callFn, limbsEq]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    vcgen [exec, step, evalE, evalArgs, sliceRes_spec p _ 0 2 4 5 (by decide) (by decide) (by decide),
      sliceRes_spec p _ 1 2 6 7 (by decide) (by decide) (by decide), eqLoop_step_spec p n]
    all_goals (subst_vars; simp_all [EqRes, St.setLoc_loc, L.St.setLoc_mem, L.Locals.init_nil,
      Locals.init_cons_zero, Locals.init_cons_succ, Sig.retVal, Sig.retOr])
    all_goals (rename_i r _ _ _ _; cases r <;> simp_all)

end eq

/-! ## `lit_match(t, i, o, l, h)`: does node `i` of tier `t` hold the slice `(o, l)`?

A `natVal` node (kind `0`) with hash `h`, length `l` and the same limbs. -/

/-- The model of `lit_match`. -/
def matchW (r p : Array Word) (_t i o l h : Word) : Bool :=
  rdW r (i * 4) == 0 && rdW r (i * 4 + 3) == h &&
    rdW r (i * 4 + 2) == l && eqW p (rdW r (i * 4 + 1)) o l 0

/-- con-ron: none — the open-addressing table's own key hash/compare (the twin's `Std.HashMap`) -/
@[no_expose] def litMatch : FunDecl := lfn (t, i, o, l, h) locals (k, e) {
  k := i * 4;
  if REC⟨t⟩[k] != 0 { return 0 };
  if REC⟨t⟩[k + 3] != h { return 0 };
  if REC⟨t⟩[k + 2] != l { return 0 };
  e := call limbs_eq(REC⟨t⟩[k + 1], o, l);
  return e
}

section match_
variable (p : Prog) (hpe : p.lookup "limbs_eq" = some limbsEq)
  (hp : p.lookup "lit_match" = some litMatch)

include hpe hp in
theorem litMatch_spec (n : Nat) (s₀ : St) (t i o l h : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "lit_match" [t, i, o, l, h]
    ⦃fun r s' => s' = s₀ ∧
      r = [if matchW (s₀.mem.arr64 (tierA REC t)) (tpool s₀.mem) t i o l h then 1 else 0]; ⊤⦄ := by
  rw [invoke_eq _ hp]
  simp only [callFn, litMatch]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs, ld64, limbsEq_spec p hpe n] <;> vc_subst <;>
    grind only [lang_grind, arena_grind, matchW]

end match_

/-! ## The `lit` table as a cons schema (`ConsLib.lean`)

The three literal kinds cons into one table (`REC`, `SLOT`, `CTL[2 + t]`): three schemas on the
same arrays, `litCS` (`natVal`, kind word `0`, `lit_match`), `litStrCS` (`strVal`, kind `1`,
`lit_match_str`) and `litBytesCS` (`byteArrayVal`, kind `2`, `lit_match_bytes`). The key is the slice `(o, l)`; the record stores the kind, the slice and its
hash; the match is a call; the key's hash is `lit_hash`'s (it reads the pool: `litKeyOK`). -/

/-- The handle word of node `0` of the persistent / scratch `lit` tier. -/
def litP : Word := 0x20000000
def litS : Word := 0xA0000000

/-- The hash of node `i` of tier `t`: its word 3. -/
def litH (m : Mem) (t i : Word) : Word := rdW (m.arr64 (tierA REC t)) (i * 4 + 3)

/-- The pool slice of a key is in bounds (what `lit_hash`'s spec needs). -/
def litKeyOK (m : Mem) (ks : List Word) : Prop :=
  pcap m < 2 ^ 64 ∧ (ks.getD 0 0).toNat + (ks.getD 1 0).toNat ≤ pcap m

/-- The schema of one literal kind: kind word `kd`, match function `mf` (model `mt`), function
names. -/
def litCSk (kd : Word) (mf fname pname : String) (mt : Array Word → Array Word → Word → Word →
    Word → Word → Word → Bool) : ConsSch where
  ra := REC
  sa := SLOT
  w := 4
  ca := 2
  P := litP
  S := litS
  tag := 8
  fname := fname
  pname := pname
  nk := 2
  mloc := 1
  mpre := some (.call [9] mf [.var 0, .bin .sub (.var 7) (.const 1), .var 1, .var 2, .var 3])
  mc := .cmp .ne (.var 9) (.const 0)
  np := 3
  room := condOf (lblk (t, o, l, h, j, c) { if len(REC⟨t⟩) >> 2 <= c { skip } })
  recW := [.const kd, .var 1, .var 2, .var 3]
  ihash := .call [2] "lit_hash" [.var 0, .var 1]
  hrec := rhsOf (lblk (t, i, h) { h := REC⟨t⟩[i * 4 + 3] })
  skipW := none
  mtM m ks t i := mt (m.arr64 (tierA REC t)) (tpool m) t i (ks.getD 0 0) (ks.getD 1 0) (ks.getD 2 0)
  qhM m ks := hashN (tpool m) (ks.getD 0 0).toNat (ks.getD 1 0).toNat
  hsM := litH
  vsM as := kd :: as
  roomM m t c := decide (m.len64 (tierA REC t) >>> (2 : Word) ≤ c)
  keyOK := litKeyOK

def litCS : ConsSch := litCSk 0 "lit_match" "lit_find" "lit_push" matchW

/-! ## `lit_find(t, o, l, h)`, `lit_push(t, o, l, h, j)`, `intern_lit(o, l)`

`lit_find` returns `(1, i, j, d)` if node `i` of tier `t` holds the slice (found at slot `j`
after `d` steps), `(0, 0, j, d)` if slot `j` is free; `lit_push` appends a node at the free slot
`lit_find` returned (aborting at `2^27` nodes or a full record array) and grows the table;
`intern_lit` is con-ron's `EStore::intern_lit` (`arena/store.rs:4260`), the arena's
`internE (.lit _)`. The handle is the arena's word: tag `8` (`ETag.lit`) in bits 31…28, the
tier in bit 27, the index below. -/

/-- con-ron: ConRon/Arena/Store.lean:94-95 ConRon.Arena.Tbl.find? -/
@[no_expose] def litFind : FunDecl := consFindG litCS

/-- The node count of tier `t`, `CTL[2 + t]`. -/
def cnt (m : Mem) (t : Word) : Word := rdW (m.arr64 CTL) (2 + t)

/-- `lit_push`'s room checks: the handle index, the record array. -/
def pushOK (m : Mem) (t : Word) : Bool :=
  decide (cnt m t < (67108864 : Word)) && decide (cnt m t < m.len64 (tierA REC t) >>> (2 : Word))

/-- con-ron: ConRon/Arena/Store.lean:97-102 ConRon.Arena.Tbl.push -/
@[no_expose] def litPush : FunDecl := consPushG litCS

/-- The model of `intern_lit`: the handle and the memory after, or `none` where the L code
aborts. `rs₀`, `rs₁`: the two probes (`[]`: the probe aborted). -/
def internW (m : Mem) (o l : Word) : Option (Word × Mem) := consInternM litCS m [o, l]

/-- con-ron: ConRon/Arena/Monad.lean:259-277 ConRon.Arena.internE
con-ron: ConRon/Arena/Monad.lean:231-257 ConRon.Arena.internNodeE -/
@[no_expose, l_impl ConRon.Arena.internE ConRon.Arena.internNodeE]
def internLit : FunDecl := consInternG litCS

/-- The store functions, as one `#eval`-able program. -/
def litProg : Prog :=
  [("lit_hash", litHash), ("limbs_eq", limbsEq), ("lit_match", litMatch), ("lit_find", litFind),
   ("lit_push", litPush), ("intern_lit", internLit)]

/-- A memory with the limbs `5`, `7`, `5`, `1 2` in the pool (top 5), 8 nodes and `SN0` slots per
tier, the scratch tier closed or open. -/
def litMem (scratch : Word) : Mem :=
  Mem.ofWords <| [((CTL : TieredArray), #[5, scratch] ++ Array.replicate 62 0)] ++
    withTiers [(POOL, #[5, 7, 5, 1, 2, 0, 0, 0]), (REC, Array.replicate 64 0),
      (SLOT, Array.replicate consTestWords 0)]

/-- Intern each slice in turn; the handles. -/
def internAll (m : Mem) : List (Word × Word) → Option (List Word)
  | [] => some []
  | (o, l) :: xs => match run litProg 100 "intern_lit" [o, l] m with
    | .ok (r, m') => (internAll m' xs).map (r.headD 0 :: ·)
    | .error _ => none

/- `5`, `7`, `5` (another copy), `1 2`, `7`: the persistent handles 0, 1, 0, 2, 1. -/
#guard internAll (litMem 0) [(0, 1), (1, 1), (2, 1), (3, 2), (1, 1)] ==
  some [0x20000000, 0x20000001, 0x20000000, 0x20000002, 0x20000001]

/- With the scratch tier open the nodes go there (the persistent tier is empty). -/
#guard internAll (litMem 1) [(0, 1), (1, 1), (2, 1)] == some [0xA0000000, 0xA0000001, 0xA0000000]

/-- 13 limbs in the pool, the slot array `slots`. -/
def litGrowMem (slots : Array Word) : Mem :=
  Mem.ofWords <| [((CTL : TieredArray), #[13] ++ Array.replicate 63 0)] ++
    withTiers [(POOL, (Array.range 13).map (UInt64.ofNat · + 1)), (REC, Array.replicate 256 0),
      (SLOT, slots)]

/- Growth: 8 slots per tier at the start; the seventh node (past 3/4 load) doubles them in place
(16 slots, words `2‥17`), which a `consMinWords` slot array holds; the thirteenth doubles them
again (32 slots), which it cannot (abort); a `consGrowWords` one holds both doublings (then all 13
nodes are found again). -/
#guard (internAll (litGrowMem (Array.replicate consMinWords 0)) ((List.range 13).map fun i => (UInt64.ofNat i, 1))).isNone
#guard (internAll (litGrowMem (Array.replicate consMinWords 0)) ((List.range 12).map fun i => (UInt64.ofNat i, 1))).isSome
#guard internAll (litGrowMem (Array.replicate consGrowWords 0))
    ((List.range 13 ++ List.range 13).map fun i => (UInt64.ofNat i, 1)) ==
  some ((List.range 13 ++ List.range 13).map fun i => 0x20000000 + UInt64.ofNat i)

/-! ## The `strVal` arm: `lit_match_str`, `lit_find_str`, `lit_push_str`, `intern_lit_str`

con-ron's `Tbl LitNode EIdx UInt64` is one combined table per tier for *both* literal kinds
(`Arena/Store.lean:302`): a `natVal` and a `strVal` share the same node array, cons table and
counts. So this arm reuses `REC`, `SLOT`, `CTL[2 + t]` as the `natVal` arm does, and reuses
`lit_hash`/`limbs_eq`/`cnt`/`pushOK`/`nSlots`/`homeW`/`baseW` unchanged: the hash is the plain
slice hash, with the kind mixed in nowhere, since a mismatched kind is rejected by the match
check (like `nstr`'s mismatched prefix), not by a separate bucket. What differs from the
`natVal` arm is just the record's kind word, checked and written as `1` instead of `0`. -/

/-- The model of `lit_match_str`: node `i` of tier `t` has kind `1`, hash `h`, length `l` and the
words of the slice `(o, l)`. -/
def matchWStr (r p : Array Word) (_t i o l h : Word) : Bool :=
  rdW r (i * 4) == 1 && rdW r (i * 4 + 3) == h &&
    rdW r (i * 4 + 2) == l && eqW p (rdW r (i * 4 + 1)) o l 0

/-- con-ron: none — the open-addressing table's own key hash/compare (the twin's `Std.HashMap`) -/
@[no_expose] def litMatchStr : FunDecl := lfn (t, i, o, l, h) locals (k, e) {
  k := i * 4;
  if REC⟨t⟩[k] != 1 { return 0 };
  if REC⟨t⟩[k + 3] != h { return 0 };
  if REC⟨t⟩[k + 2] != l { return 0 };
  e := call limbs_eq(REC⟨t⟩[k + 1], o, l);
  return e
}

section matchStr
variable (p : Prog) (hpe : p.lookup "limbs_eq" = some limbsEq)
  (hp : p.lookup "lit_match_str" = some litMatchStr)

include hpe hp in
theorem litMatchStr_spec (n : Nat) (s₀ : St) (t i o l h : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "lit_match_str" [t, i, o, l, h]
    ⦃fun r s' => s' = s₀ ∧
      r = [if matchWStr (s₀.mem.arr64 (tierA REC t)) (tpool s₀.mem) t i o l h then 1 else 0]; ⊤⦄ := by
  rw [invoke_eq _ hp]
  simp only [callFn, litMatchStr]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs, ld64, limbsEq_spec p hpe n] <;> vc_subst <;>
    grind only [lang_grind, arena_grind, matchWStr]

end matchStr

def litStrCS : ConsSch := litCSk 1 "lit_match_str" "lit_find_str" "lit_push_str" matchWStr

/-- con-ron: ConRon/Arena/Store.lean:94-95 ConRon.Arena.Tbl.find? -/
@[no_expose] def litFindStr : FunDecl := consFindG litStrCS

/-- con-ron: ConRon/Arena/Store.lean:97-102 ConRon.Arena.Tbl.push -/
@[no_expose] def litPushStr : FunDecl := consPushG litStrCS

/-- The model of `intern_lit_str`: the handle and the memory after, or `none` where the L code
aborts. Shares the `natVal` arm's handle words (`litP`, `litS`): the two literal kinds cons into
the same table. -/
def internWStr (m : Mem) (o l : Word) : Option (Word × Mem) := consInternM litStrCS m [o, l]

/-- con-ron: ConRon/Arena/Monad.lean:259-277 ConRon.Arena.internE
con-ron: ConRon/Arena/Monad.lean:231-257 ConRon.Arena.internNodeE -/
@[no_expose, l_impl ConRon.Arena.internE ConRon.Arena.internNodeE]
def internLitStr : FunDecl := consInternG litStrCS

/-- The `strVal` store functions, as one `#eval`-able program. -/
def litProgStr : Prog :=
  [("lit_hash", litHash), ("limbs_eq", limbsEq), ("lit_match_str", litMatchStr),
   ("lit_find_str", litFindStr), ("lit_push_str", litPushStr), ("intern_lit_str", internLitStr)]

/-! ## The `byteArrayVal` arm: `lit_match_bytes`, `lit_find_bytes`, `lit_push_bytes`, `intern_lit_bytes`

A byte array literal (lean4#16917) has the string arm's representation: a pool slice holding its
bytes, one byte per word, so a string literal's UTF-8 slice is also a byte array literal's (the
projection `String` field `0` of a string literal interns the byte array literal on the string
node's own slice, no copy). Only the kind word differs: `2`. -/

/-- The model of `lit_match_bytes`: node `i` of tier `t` has kind `2`, hash `h`, length `l` and
the words of the slice `(o, l)`. -/
def matchWBytes (r p : Array Word) (_t i o l h : Word) : Bool :=
  rdW r (i * 4) == 2 && rdW r (i * 4 + 3) == h &&
    rdW r (i * 4 + 2) == l && eqW p (rdW r (i * 4 + 1)) o l 0

/-- con-ron: none — the open-addressing table's own key hash/compare (the twin's `Std.HashMap`) -/
@[no_expose] def litMatchBytes : FunDecl := lfn (t, i, o, l, h) locals (k, e) {
  k := i * 4;
  if REC⟨t⟩[k] != 2 { return 0 };
  if REC⟨t⟩[k + 3] != h { return 0 };
  if REC⟨t⟩[k + 2] != l { return 0 };
  e := call limbs_eq(REC⟨t⟩[k + 1], o, l);
  return e
}

section matchBytes
variable (p : Prog) (hpe : p.lookup "limbs_eq" = some limbsEq)
  (hp : p.lookup "lit_match_bytes" = some litMatchBytes)

include hpe hp in
theorem litMatchBytes_spec (n : Nat) (s₀ : St) (t i o l h : Word) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "lit_match_bytes" [t, i, o, l, h]
    ⦃fun r s' => s' = s₀ ∧
      r = [if matchWBytes (s₀.mem.arr64 (tierA REC t)) (tpool s₀.mem) t i o l h then 1 else 0]; ⊤⦄ := by
  rw [invoke_eq _ hp]
  simp only [callFn, litMatchBytes]
  cases n with
  | zero => vcgen [exec] <;> grind
  | succ n =>
    vcgen [exec, step, evalE, evalC, evalArgs, setLoc, setLocs, ld64, limbsEq_spec p hpe n] <;> vc_subst <;>
    grind only [lang_grind, arena_grind, matchWBytes]

end matchBytes

def litBytesCS : ConsSch := litCSk 2 "lit_match_bytes" "lit_find_bytes" "lit_push_bytes" matchWBytes

/-- con-ron: ConRon/Arena/Store.lean:94-95 ConRon.Arena.Tbl.find? -/
@[no_expose] def litFindBytes : FunDecl := consFindG litBytesCS

/-- con-ron: ConRon/Arena/Store.lean:97-102 ConRon.Arena.Tbl.push -/
@[no_expose] def litPushBytes : FunDecl := consPushG litBytesCS

/-- The model of `intern_lit_bytes`: the handle and the memory after, or `none` where the L code
aborts. The same table and handle words as the other two kinds. -/
def internWBytes (m : Mem) (o l : Word) : Option (Word × Mem) := consInternM litBytesCS m [o, l]

/-- con-ron: ConRon/Arena/Monad.lean:259-277 ConRon.Arena.internE
con-ron: ConRon/Arena/Monad.lean:231-257 ConRon.Arena.internNodeE -/
@[no_expose, l_impl ConRon.Arena.internE ConRon.Arena.internNodeE]
def internLitBytes : FunDecl := consInternG litBytesCS

/-! ## The specs: the library's, from the table's obligations -/

theorem ite_bneC (b : Bool) : ((if b = true then (1 : Word) else 0) != 0) = b := by
  cases b <;> rfl

theorem dec_le_not_lt (x y : Word) : decide (x ≤ y) = !decide (y < x) := by
  by_cases h : y < x
  · have : ¬ x ≤ y := fun h' => absurd h (UInt64.not_lt.mpr h')
    simp [h, this]
  · have : x ≤ y := UInt64.not_lt.mp h
    simp [h, this]

section specs
variable (p : Prog)

theorem litCSk_room (kd : Word) (mf fname pname : String)
    (mt : Array Word → Array Word → Word → Word → Word → Word → Word → Bool) :
    RoomOK (litCSk kd mf fname pname mt) := fun s => by
  simp only [litCSk, condOf, Cond.pval, Expr.pval, Cmp.eval, BinOp.eval]; rfl

theorem litCSk_recs (kd : Word) (mf fname pname : String)
    (mt : Array Word → Array Word → Word → Word → Word → Word → Word → Bool) :
    CRecOK (litCSk kd mf fname pname mt) := ⟨by
      intro e he s s' h
      simp only [litCSk, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;> simp [Expr.pval, h],
    fun s => by simp [litCSk, argsOf, Expr.pval, List.range_succ]⟩

theorem litCSk_ihash (kd : Word) (mf fname pname : String)
    (mt : Array Word → Array Word → Word → Word → Word → Word → Word → Bool)
    (hph : p.lookup "lit_hash" = some litHash) : IHashOK p (litCSk kd mf fname pname mt) := by
  intro n s₀
  apply triple_pre_and
  rintro ⟨hs, hb⟩
  simp only [litCSk, argsOf, List.range_succ, List.range_zero, List.map, List.nil_append,
    List.cons_append, List.getD_cons_zero, List.getD_cons_succ] at hs hb ⊢
  vcgen [step, evalArgs, evalE, setLocs,
    litHash_spec p hph n] <;> vc_subst
  all_goals simp_all [St.setLocs_cons, St.setLocs_nil]

theorem litOK (hph : p.lookup "lit_hash" = some litHash) (hpe : p.lookup "limbs_eq" = some limbsEq)
    (hpm : p.lookup "lit_match" = some litMatch) : ConsOK p litCS where
  match_ := by
    intro n s₀
    simp only [litCS, litCSk]
    vcgen [step, evalArgs, evalE, setLocs, litMatch_spec p hpe hpm n]
    all_goals simp_all [St.setLocs_cons, St.setLocs_nil, Keep1, Cond.pval, Expr.pval, Cmp.eval,
      BinOp.eval, argsOf, List.range_succ, St.setLoc_loc, L.St.setLoc_mem]
    all_goals first
      | (intro z hz; simp [St.setLoc_loc, hz])
      | exact ite_bneC _
  ihashG := fun h => by simp [litCS, litCSk] at h
  qpure := fun h => by simp [litCS, litCSk] at h
  mloc := fun _ => by simp [litCS, litCSk]
  hrec := fun s => by simp [litCS, litCSk, rhsOf, L.Notation.blk, Expr.pval, BinOp.eval, rd64_rdWC, litH]
  ihash := litCSk_ihash p _ _ _ _ _ hph
  pre := rfl
  colA := by simp [litCS, litCSk]
  recs := litCSk_recs _ _ _ _ _
  room := litCSk_room _ _ _ _ _
  skips := by intro e he; simp [litCS, litCSk] at he
  push_np := by decide
  arrs := by decide

theorem litStrOK (hph : p.lookup "lit_hash" = some litHash)
    (hpe : p.lookup "limbs_eq" = some limbsEq)
    (hpm : p.lookup "lit_match_str" = some litMatchStr) : ConsOK p litStrCS where
  match_ := by
    intro n s₀
    simp only [litStrCS, litCSk]
    vcgen [step, evalArgs, evalE, setLocs, litMatchStr_spec p hpe hpm n]
    all_goals simp_all [St.setLocs_cons, St.setLocs_nil, Keep1, Cond.pval, Expr.pval, Cmp.eval,
      BinOp.eval, argsOf, List.range_succ, St.setLoc_loc, L.St.setLoc_mem]
    all_goals first
      | (intro z hz; simp [St.setLoc_loc, hz])
      | exact ite_bneC _
  ihashG := fun h => by simp [litStrCS, litCSk] at h
  qpure := fun h => by simp [litStrCS, litCSk] at h
  mloc := fun _ => by simp [litStrCS, litCSk]
  hrec := fun s => by simp [litStrCS, litCSk, rhsOf, L.Notation.blk, Expr.pval, BinOp.eval, rd64_rdWC, litH]
  ihash := litCSk_ihash p _ _ _ _ _ hph
  pre := rfl
  colA := by simp [litStrCS, litCSk]
  recs := litCSk_recs _ _ _ _ _
  room := litCSk_room _ _ _ _ _
  skips := by intro e he; simp [litStrCS, litCSk] at he
  push_np := by decide
  arrs := by decide

theorem litBytesOK (hph : p.lookup "lit_hash" = some litHash)
    (hpe : p.lookup "limbs_eq" = some limbsEq)
    (hpm : p.lookup "lit_match_bytes" = some litMatchBytes) : ConsOK p litBytesCS where
  match_ := by
    intro n s₀
    simp only [litBytesCS, litCSk]
    vcgen [step, evalArgs, evalE, setLocs, litMatchBytes_spec p hpe hpm n]
    all_goals simp_all [St.setLocs_cons, St.setLocs_nil, Keep1, Cond.pval, Expr.pval, Cmp.eval,
      BinOp.eval, argsOf, List.range_succ, St.setLoc_loc, L.St.setLoc_mem]
    all_goals first
      | (intro z hz; simp [St.setLoc_loc, hz])
      | exact ite_bneC _
  ihashG := fun h => by simp [litBytesCS, litCSk] at h
  qpure := fun h => by simp [litBytesCS, litCSk] at h
  mloc := fun _ => by simp [litBytesCS, litCSk]
  hrec := fun s => by simp [litBytesCS, litCSk, rhsOf, L.Notation.blk, Expr.pval, BinOp.eval, rd64_rdWC, litH]
  ihash := litCSk_ihash p _ _ _ _ _ hph
  pre := rfl
  colA := by simp [litBytesCS, litCSk]
  recs := litCSk_recs _ _ _ _ _
  room := litCSk_room _ _ _ _ _
  skips := by intro e he; simp [litBytesCS, litCSk] at he
  push_np := by decide
  arrs := by decide

theorem pushOK_eqC (m : Mem) (t : Word) : pushOK m t = pushOKC litCS m t := by
  rw [pushOK, pushOKC, L.decide_lt_eq_not_decide_le (cnt m t) (m.len64 (tierA REC t) >>> 2)]; rfl

section kinds
variable (hph : p.lookup "lit_hash" = some litHash) (hpe : p.lookup "limbs_eq" = some limbsEq)

include hph hpe in
include hph hpe in
include hph hpe in
theorem internLit_spec (hpm : p.lookup "lit_match" = some litMatch)
    (hpf : p.lookup "lit_find" = some litFind) (hpp : p.lookup "lit_push" = some litPush)
    (hp : p.lookup "intern_lit" = some internLit) (n : Nat) (s₀ : St) (o l : Word)
    (hs : pcap s₀.mem < 2 ^ 64) (hb : o.toNat + l.toNat ≤ pcap s₀.mem) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "intern_lit" [o, l]
    ⦃fun r s' => LocEq s' s₀ ∧ internW s₀.mem o l = some (r.headD 0, s'.mem); ⊤⦄ :=
  consInternG_spec p litCS (litOK p hph hpe hpm) hpf hpp "intern_lit" hp n s₀ [o, l] rfl ⟨hs, hb⟩

include hph hpe in
theorem internLitStr_spec (hpm : p.lookup "lit_match_str" = some litMatchStr)
    (hpf : p.lookup "lit_find_str" = some litFindStr) (hpp : p.lookup "lit_push_str" = some litPushStr)
    (hp : p.lookup "intern_lit_str" = some internLitStr) (n : Nat) (s₀ : St) (o l : Word)
    (hs : pcap s₀.mem < 2 ^ 64) (hb : o.toNat + l.toNat ≤ pcap s₀.mem) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "intern_lit_str" [o, l]
    ⦃fun r s' => LocEq s' s₀ ∧ internWStr s₀.mem o l = some (r.headD 0, s'.mem); ⊤⦄ :=
  consInternG_spec p litStrCS (litStrOK p hph hpe hpm) hpf hpp "intern_lit_str" hp n s₀ [o, l] rfl
    ⟨hs, hb⟩

include hph hpe in
theorem internLitBytes_spec (hpm : p.lookup "lit_match_bytes" = some litMatchBytes)
    (hpf : p.lookup "lit_find_bytes" = some litFindBytes)
    (hpp : p.lookup "lit_push_bytes" = some litPushBytes)
    (hp : p.lookup "intern_lit_bytes" = some internLitBytes) (n : Nat) (s₀ : St) (o l : Word)
    (hs : pcap s₀.mem < 2 ^ 64) (hb : o.toNat + l.toNat ≤ pcap s₀.mem) :
    ⦃fun s => s = s₀⦄
    invoke p (exec p n) "intern_lit_bytes" [o, l]
    ⦃fun r s' => LocEq s' s₀ ∧ internWBytes s₀.mem o l = some (r.headD 0, s'.mem); ⊤⦄ :=
  consInternG_spec p litBytesCS (litBytesOK p hph hpe hpm) hpf hpp "intern_lit_bytes" hp n s₀ [o, l]
    rfl ⟨hs, hb⟩

end kinds

end specs

end L.Arena
