# Lane ronsync12: the con-ron sync d4857e19 → 56d3c2f1

Lane of 2026-11-30 (Opus), con-ron `d4857e19 → 56d3c2f1` (#189's merge commit b7cdb73e and task
#190, 10 commits), con-leche `d8e621ea → b3998526` (#639 and #640, 12 commits). Both revisions
are pushed; `scripts/bump-con-ron.sh` fetched nothing (the reference clones had them).

## 0. Footprint

`_tmp/bump-56d3c2f1/report.{txt,md,json}`.

**Upstream.** Both tasks change the executed checker (con-ron's binary differs from the previous
pin on exactly the 13 new con-leche fixtures).

* con-leche #639 (con-ron #190): the JSON string decoder `unescape` is replaced by `unescapeGo`,
  which decodes each raw run up to the next backslash (`runEnd`) with `String.fromUTF8?` and each
  escape on its own (`escChar`, `hex4` by arithmetic); a `\u` escape of a surrogate must be a high
  one followed by a `\u` escape of a low one, else the string is an error (`ErrTag.badSurrogate`;
  before, a lone surrogate decoded to U+FFFD). `hex3`, `utf8Of`, `replacementChar` are gone. A scan
  error tagged `badUtf8` or `badSurrogate` is now `.invalid` (exit 1) instead of `.internal`
  (`ScanErr.toError`, the twin's `scanErrToError`, used by `feedChunk`/`applyFinalLine`).
* con-leche #640 (con-ron #190): `IndTypeRec`/`IndRecRec` carry `all` (a required key: the key
  masks become 2047); `validateIndD` checks right after resolving the type names that every type
  and recursor record's `all`, resolved, is the block's type names in order (`allMismatchD`), else
  `.invalid`.

**Report.** con-leche: definitions 20 changed, 7 new, 4 removed; types 4 changed (`ErrTag`,
`IndTypeRec`, `IndRecRec`, `ScanStop`); theorems 8 changed, 14 new. con-ron: definitions 5
changed, 2 new; theorems 4 changed, 4 new. L items to re-check: 36 (33 citations changed, 9
gone, 25 through a changed helper); 65 citations moved, 27 comment-only. Declarations of ours
affected: 160 (94 theorems) in 44 files, 54 more through a changed type only. Changed twin
definitions nothing of ours cites: 25 (6 new, 4 removed). `pins/` did not move; con-leche's test
expectations did (13 new fixtures). Toolchain: upstream still v4.36.0.

**Patches.** All eight apply. `con-ron/0002` (bridge toolchain) gets one more site:
`allMismatch_loop_run`'s loop hypothesis in the `Prod` shape our toolchain's `do` elaborator
builds (upstream's toolchain builds an `MProd` with a `have _r`).

**Markers**: 67 after the bump.
