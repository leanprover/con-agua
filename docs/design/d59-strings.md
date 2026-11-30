# Lane d59-strings: a string that is no `String` is a reject (D59)

Lane of 2026-11-30 (Opus), on master 5fa641e48 (con-ron 56d3c2f1, con-leche b3998526).

## 1. What the twin does

con-leche #639 (con-ron #190): `scanString`/`unescapeGo` fail with the tag `badUtf8` (bytes that
are not UTF-8) or `badSurrogate` (a `\u` escape of a surrogate that is not the first half of a
pair). Every scanner on the way up (`scanStrNameLoop`, `scanDefDeclLoop`, `scanQuotDeclLoop`,
`scanLineLoop`, `scanLineFwd`) passes the error on unchanged (`.err err => .err err`), and
`feedChunk`/`applyFinalLine` turn it into `scanErrToError`, which is `.invalid` for these two
tags and `.internal` for every other.

## 2. Design: the tag travels in the scanners' result word

L's scanners answered a position or `0`. Now a scanner that reads a string answers one of two
codes above every position (`badUtf8W = 2^64-1`, `badSurW = 2^64-2`, `IsBad`,
`Scan/Common.lean`) where con-leche fails with one of the two tags. Only the four places where
con-leche calls `scanString` propagate a code; the code goes the twin's way up:

* `scan_string` (`unescape`, `u_next`): `u_next` answers `badSurW` for a surrogate without its
  pair and `0` for a second `\u` without digits (con-leche's `badEscape`); a raw run that is not
  UTF-8 answers `badUtf8W`. `unescN`/`scanStringN` give the codes; `StrLink.scanString_eq` is now
  exact in `resW` (position or `errW` of the tag).
* the record loops: `objN` takes `smask`, the bits of its string keys (`str` 2, `safety` 16,
  `kind` 1; `0` for the 15 other records), and answers a string key's code; L's string arm
  `armStr` returns it. `objN_agree` (one generic theorem) relates a loop to `objN` by `ResAgree`:
  `okW` agrees with the code read as `0`, and a code is the loop's `resW`. Without string keys
  `objN` never answers a code (`objN_notBad`), so `objN_link` keeps its statement.
* the line: `lineN`/`lineLoop` answer the code of a string key (`lineStr`: 56, 57, 12, 49);
  `lineLoop_link` is in `ResAgree` form; `lineFwd_link` keeps its statement (`scan_line` answers
  `(0, 0)` on any failure), and `lineFwd_bad` says a code is con-leche's `scanLineFwd`'s failure.
* the front: `sub_rec` (the `str` key), `line_rec` (`lrStepN`: a string key's bad string before
  the dispatch `lrStepD`) answer the code; `front_line` returns `(2, c)`; `front_run` aborts
  with `R_STRING_IS_NOT` (`badUtf8W`) or `R_STRING_ESCAPES_A` (`badSurW`), class reject, the
  twin's messages (`ErrTag.describe` with the offset; rows added by hand: `reasons.py --add` does
  not see them, they are built by `ScanErr.render`).

Soundness needs only that a code is the twin's failure (`ResAgree.bad`); the converse (every
twin reject of this kind is L's) is checked by `diff-e2e`, not proved.

## 3. Proofs
