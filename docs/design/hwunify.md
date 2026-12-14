# Lane hwunify: one handle-bound predicate

**Question** (the user, 2026-12-14). The proofs carry many `HW` hypotheses (a handle word is
below `2^32`). How much do they cost? Would 32-bit words in L, or L tracking that a word has only
its low half set, pay? What can be simplified?

Base: master `f0979a916` (after ronsync21).

## Measurement (before)

* About 2,300 lines mention the handle bound out of about 496,000 Lean lines (≈ 0.45 %): 1,176
  `HW`, 1,123 spelled out as `w.toNat < 2 ^ 32`. The densest file (`WhnfCoreProj.lean`) has 33
  such lines in 910.
* Of the `HW` lines, about 780 are hypotheses `(hx : HW x)` and about 190 are conjuncts of a
  post (`… = decE (r.headD 0) ∧ HW (r.headD 0)`). About 70 are `have`s.
* The bound does work in two places only: injectivity of the decoding (`decI_inj`, 104 uses;
  `decE_beq`) and the bit fields of a decoded handle (`decE_tag`, 69 uses), because
  `decE w = Idx.ofWord w.toUInt32` drops the high half.
* One fact, four spellings: `HW` (a `def` in `WhnfBase.lean`), `H` (an `abbrev` in
  `IndStubs.lean`, with `hw_of_h` between them), the raw bound, and the bound inside `decW0E`/`DW`.
* About 90 proofs were literal noise: `by unfold HW; decide`, `by show HW (0 : Word); unfold HW;
  decide`.

## Decision: no change to L

A 32-bit type in L (or a "low half only" analysis) would discharge the bound automatically at
call returns, where it is already one passed hypothesis. It would not remove the bound from the
relation: the specs compare handles through `decE w`, which needs it for injectivity however L
computes `w`. Handles read from 64-bit tables still need the store invariant (unless every such
table moved to `ld32t`), and building a handle (`hdW g t i`) still needs its no-overflow proof.
The cost is L's semantics, the compiler's correctness (upper halves zero through register
allocation), the `l_model` generator and vcgen. Lane w32survey (`w32.md`) came to the same
answer from the memory side.

## What changed

* `HW` is an `abbrev` beside `decE` in `Refine.lean` (it was a `def` in `WhnfBase.lean`): `omega`
  and `decide` read it as the bound, so it and `w.toNat < 2 ^ 32` are interchangeable without
  `unfold`. A `rw`/`simp` that rewrites inside `(…).toNat` still needs `unfold HW` first (30
  sites).
* `H` (`IndStubs.lean`) and `hw_of_h` (`IndTwin.lean`) are gone; every use says `HW` (1,130
  renames, `L.Ind.H` qualified uses included).
* 716 raw bounds in statements say `HW`: in a theorem's signature, or a definition's or
  structure's body, wherever the same term is decoded as a handle (`decE t`, `decI t`) in that
  declaration. Bounds on non-handles and bounds inside proofs keep the raw form (471 left).
* Literal goals: `by unfold HW; decide` is `by decide`, and `by show HW (n : Word); unfold HW;
  decide` is `by show HW (n : Word); decide` (the `show` stays: it reduces goals such as
  `HW (([0, 0], m).fst.headD 0)` to a closed one).

After: `HW` on 2,651 lines, raw handle bounds 471 (from 1,123), `unfold HW` 30.

## Bundling the bound into the decoding: measured, not done

The second idea was to state results as one relation instead of a value and a bound side by
side. Two forms:

* **Encoding** (`r.headD 0 = enc x`, `enc x = x.word.toUInt64`): the bound vanishes (every
  `enc x` is below `2^32`, `idx_word_lt32`) and injectivity is unconditional. But a word result
  is not a variable, so it cannot be substituted: the files using `decW0E` alone destructure it
  with `⟨…, rfl⟩` 565 times, and each would become an explicit rewrite.
* **Bundled decoding** (`DW w x := HW w ∧ decI w = x`, as `DeclDivModSpec/EqAt1.lean` and
  `decW0E` already do): keeps `⟨h, rfl⟩`. But only 58 places in the tree state a decoded value
  and its bound as adjacent conjuncts. Elsewhere `HW e` is a precondition and the spec applies
  `decE e` inline (`whnf … (decE e)`); bundling those adds an `EIdx` variable per theorem
  instead of removing anything.

Neither pays for a migration. New code should use the bundled form where a result's value and
bound travel together (`decW0E`, `DW`).
