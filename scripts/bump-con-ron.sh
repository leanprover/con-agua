#!/usr/bin/env bash
# scripts/bump-con-ron.sh: move the twin (con-ron, and the con-leche it pins) to another revision.
# PLAN.md, "Bumping the twin".
#
# con-ron's Lean package (its `proof/` directory) is a Lake dependency (`lakefile.toml`, `[[require]]
# con-ron`, pinned by `rev`); con-leche comes through con-ron's own manifest, at the revision con-ron
# pins. `lake-manifest.json` records both (scripts/twin.py reads them). Aeneas, Mathlib and the rest
# of con-ron's dependencies are cloned with it, never built (nothing here imports them).
#
#   scripts/bump-con-ron.sh <rev>              bump to con-ron <rev> (a commit, tag or origin/HEAD)
#   scripts/bump-con-ron.sh --no-code <rev>    the bump when no code of ours changes (PLAN.md, "A sync
#                                              without code changes"): steps 1 to 5 without markers, then
#                                              scripts/gates.sh --no-code, which builds once
#   scripts/bump-con-ron.sh --check            the pins agree: lakefile.toml's con-ron rev is the
#                                              manifest's, from GitHub (not a local path), and the
#                                              manifest's con-leche is the one con-ron pins (the
#                                              gate `twin`)
#   scripts/bump-con-ron.sh --report <rev>     the impact of bumping to <rev>, before the bump: changes
#                                              nothing but _tmp/bump-<short>/ (report.md, report.json)
#
# The report (also the first step of a bump) says: the commit counts and upstream's own task
# headings between the revisions (read those first: they say whether a change touches the executed
# checker or only upstream's proofs), the toolchain, the twin's Lean files changed, whether
# con-leche's pins/ and test expectations moved (pins.bin, diff-e2e.py), and
# `scripts/provenance.py report <rev>`: every twin declaration that changed, the L items whose
# citation it hits (directly or through a changed helper below a cited declaration), their
# `@[refines]` theorems, and the declarations of ours that mention them. The upstream histories come
# from the reference clones _tmp/ref/<repo> (cloned and fetched as needed).
#
# A bump (run it in a worktree, on a branch, with lakefile.toml and lake-manifest.json committed):
#   1. resolves <rev> and reads the con-leche rev con-ron pins there (a commit not yet pushed, of
#      either repository, is fetched from the local checkout beside this one, $CON_RON_LOCAL /
#      $CON_LECHE_LOCAL: `fetch_local_rev`; the pins name GitHub all the same, so a fresh clone
#      builds only once the commit is pushed: push con-leche and con-ron before con-agua);
#   2. writes the report of --report;
#   3. gives the worktree a private .lake/packages (scripts/new-worktree.sh symlinks the main tree's,
#      which `lake update` must not rewrite under the other worktrees), sets the rev in lakefile.toml
#      and runs `lake update` (MATHLIB_NO_CACHE_ON_UPDATE=1: Mathlib's hook would unpack 7 GB of
#      oleans nothing here uses), then --check;
#   4. regenerates scripts/census-rust.tsv from the new Rust;
#   5. runs `scripts/provenance.py update --old <old con-ron rev>` (no build needed): relocates
#      the `con-ron:`/`con-leche:` citations of our L code, puts a CHANGED marker on every item
#      whose cited twin code (or a helper right below it) changed, prints the diffs; the
#      findings also go to _tmp/bump-<short>/provenance.json. This is the work queue;
#   6. builds (`scripts/lake build` and con-ron's `ConRonBridge`), log in _tmp/bump-<short>/build.log,
#      and prints the files with errors;
#   7. runs the census (counts only).
# Nothing is committed. Afterwards: fix the build, commit, and announce the bump (the lane's journal):
# what changed upstream (the changed-files list above). After landing, the main tree's
# .lake/packages follows the new manifest at its next `scripts/lake build`.
set -euo pipefail

root="$(git rev-parse --show-toplevel)"
cd "$root"

rev_of() { python3 scripts/twin.py rev "$1"; }
# The reference clones live in the main checkout's _tmp/ref, shared by all worktrees (a lane's
# worktree has no _tmp/ref of its own; resolving it there made --check clone afresh or silently
# compare against an empty pristine tree).
main_root="$(dirname "$(git rev-parse --path-format=absolute --git-common-dir)")"
ref_dir() { echo "$main_root/_tmp/ref/$1"; }

ensure_ref() { # repo [rev]
  local d; d="$(ref_dir "$1")"
  if [[ ! -d "$d/.git" ]]; then
    mkdir -p "$(dirname "$d")"
    git clone -q "https://github.com/leanprover/$1.git" "$d"
  fi
  if [[ -n "${2:-}" ]] && ! git -C "$d" cat-file -e "$2^{commit}" 2>/dev/null; then
    git -C "$d" fetch -q origin
    fetch_local_rev "$1" "$2"
    git -C "$d" cat-file -e "$2^{commit}" || { echo "bump-con-ron: $2 not in $d, even after fetch" >&2; exit 1; }
  fi
}

# A revision that is not on GitHub yet (a local, unpushed commit): when the reference clone still
# lacks it after fetching origin, fetch every branch of the local checkout of <repo> into its
# refs/remotes/local/* (with a third argument: the same for the clone at that path). The checkout is
# $CON_RON_LOCAL / $CON_LECHE_LOCAL, by default the repository's directory beside this one's main
# checkout (~/p/con-ron next to ~/p/con-agua). The bump then builds only here until the commit is pushed.
local_dir() { # repo
  case "$1" in
    con-ron) echo "${CON_RON_LOCAL:-$(dirname "$main_root")/con-ron}" ;;
    con-leche) echo "${CON_LECHE_LOCAL:-$(dirname "$main_root")/con-leche}" ;;
  esac
}
fetch_local_rev() { # repo rev [clone]
  local d src; d="${3:-$(ref_dir "$1")}"; src="$(local_dir "$1")"
  git -C "$d" cat-file -e "$2^{commit}" 2>/dev/null && return 0
  git -C "$src" cat-file -e "$2^{commit}" 2>/dev/null || return 0
  echo "bump-con-ron: $1 $2 is not on origin: fetching it from the local checkout $src (UNPUSHED: push it before con-agua)" >&2
  git -C "$d" fetch -q "$src" '+refs/heads/*:refs/remotes/local/*'
}

# Our text that quotes a pinned revision: the lakefile's rev in the link gate's expectation, and OVERVIEW.md's
# links into con-leche whose cited lines did not change (another link keeps its revision and is reported).
move_revs() { # old con-ron, new con-ron, old con-leche, new con-leche
  local link path a b d; d="$(ref_dir con-leche)"
  sed -i "s/$1/$2/" scripts/overview-links-expected.txt
  grep -oE "con-leche/blob/$3/[^)# ]+#L[0-9]+(-L[0-9]+)?" OVERVIEW.md | sort -u | while read -r link; do
    path="${link#*"$3"/}"; a="${path#*#L}"; b="${a#*-L}"; a="${a%-L*}"; path="${path%#*}"
    if [[ "$(git -C "$d" show "$3:$path" | sed -n "${a},${b}p")" == "$(git -C "$d" show "$4:$path" | sed -n "${a},${b}p")" ]]; then
      sed -i "s|$link|${link/$3/$4}|" OVERVIEW.md
    else
      echo "OVERVIEW.md: the lines of $link changed; still linked at the old revision"
    fi
  done
}

scratch() { local d; mkdir -p "$root/_tmp"; d="$(mktemp -d -p "$root/_tmp" bump.XXXXXX)"; echo "$d"; }

# The con-leche revision con-ron pins at <rev> (its proof/lake-manifest.json).
leche_pin() { # con-ron rev
  git -C "$(ref_dir con-ron)" show "$1:proof/lake-manifest.json" \
    | python3 -c 'import json,sys; print(next(p["rev"] for p in json.load(sys.stdin)["packages"] if "con-leche" in p["name"]))'
}

# The `[[require]] con-ron` entry of lakefile.toml: its git URL and rev.
req_field() { # git|rev
  awk -v f="$1" '/^\[\[require\]\]/ { r = 0 } /^name = "con-ron"/ { r = 1 }
                 r && $1 == f { gsub(/"/, "", $3); print $3 }' lakefile.toml
}

check() {
  local ok=0 url want_url="https://github.com/leanprover/con-ron" req man pin
  url="$(req_field git)"; req="$(req_field rev)"; man="$(rev_of con-ron)"
  if [[ "$url" != "$want_url" && "$url" != "$want_url.git" ]]; then
    echo "lakefile.toml requires con-ron from $url, not $want_url (a local path or a fork must not land)"; ok=1
  fi
  if [[ "$req" != "$man" ]]; then
    echo "lakefile.toml pins con-ron $req, lake-manifest.json $man: run lake update (scripts/bump-con-ron.sh)"; ok=1
  fi
  # con-leche: exactly the revision con-ron pins (Lake takes it from con-ron's manifest; a pin of
  # our own would override it)
  local pkg; pkg="$(python3 scripts/twin.py dir con-ron)/lake-manifest.json"
  if [[ -f "$pkg" ]] && git -C "$(dirname "$pkg")" rev-parse -q --verify "$man^{commit}" >/dev/null 2>&1 \
     && [[ "$(git -C "$(dirname "$pkg")" rev-parse HEAD)" == "$man" ]]; then
    pin="$(python3 -c 'import json,sys; print(next(p["rev"] for p in json.load(open(sys.argv[1]))["packages"] if "con-leche" in p["name"]))' "$pkg")"
  else
    ensure_ref con-ron "$man"; pin="$(leche_pin "$man")"
  fi
  if [[ "$pin" != "$(rev_of con-leche)" ]]; then
    echo "lake-manifest.json pins con-leche $(rev_of con-leche), con-ron ${man:0:8} pins $pin"; ok=1
  fi
  [[ $ok == 0 ]] && echo "twin: con-ron ${man:0:8} from $url, con-leche $(rev_of con-leche | cut -c1-8) as con-ron pins it: ok"
  return $ok
}

# The impact of moving to <rev>, written to _tmp/bump-<short>/report.{txt,md,json}; nothing else changes.
report() { # rev
  local want="$1" old_cr old_cl new_cr new_cl short work tmp
  old_cr="$(rev_of con-ron)"; old_cl="$(rev_of con-leche)"
  ensure_ref con-ron "$old_cr"; ensure_ref con-leche "$old_cl"
  ensure_ref con-ron "$want"
  git -C "$(ref_dir con-ron)" cat-file -e "$want^{commit}" 2>/dev/null \
    || git -C "$(ref_dir con-ron)" fetch -q origin
  new_cr="$(git -C "$(ref_dir con-ron)" rev-parse --verify "$want^{commit}")"
  new_cl="$(leche_pin "$new_cr")"
  ensure_ref con-leche "$new_cl"
  short="${new_cr:0:8}"
  work="$root/_tmp/bump-$short"
  mkdir -p "$work"
  {
  echo "== con-ron   ${old_cr:0:8} -> ${new_cr:0:8} ($(git -C "$(ref_dir con-ron)" rev-list --count "$old_cr..$new_cr") commits)"
  echo "== con-leche ${old_cl:0:8} -> ${new_cl:0:8} ($(git -C "$(ref_dir con-leche)" rev-list --count "$old_cl..$new_cl") commits)"
  echo "   toolchain: con-ron $(git -C "$(ref_dir con-ron)" show "$new_cr:proof/lean-toolchain"), con-leche $(git -C "$(ref_dir con-leche)" show "$new_cl:lean-toolchain"), ours $(cat lean-toolchain)"
  echo "== upstream's task sections between the two revisions (read them first)"
  git -C "$(ref_dir con-leche)" diff -U0 "$old_cl" "$new_cl" -- DESIGN.md | sed -n 's/^+\(##\{1,2\} [Tt][Aa][Ss][Kk] .*\)/   con-leche \1/p'
  git -C "$(ref_dir con-ron)" diff -U0 "$old_cr" "$new_cr" -- DESIGN.md | sed -n 's/^+\(##\{1,2\} [Tt][Aa][Ss][Kk] .*\)/   con-ron   \1/p'
  echo "== the twin's Lean files changed"
  echo "   con-ron  : $(git -C "$(ref_dir con-ron)" diff --shortstat "$old_cr" "$new_cr" -- proof/ConRon proof/ConRon.lean)"
  git -C "$(ref_dir con-ron)" diff --dirstat=files,5 "$old_cr" "$new_cr" -- proof/ConRon | sed 's/^/     /'
  echo "   con-ron's lakefile and manifest: $(git -C "$(ref_dir con-ron)" diff --shortstat "$old_cr" "$new_cr" -- proof/lakefile.toml proof/lake-manifest.json proof/lean-toolchain)"
  echo "   con-leche: $(git -C "$(ref_dir con-leche)" diff --shortstat "$old_cl" "$new_cl" -- ConLeche ConLeche.lean lakefile.lean native pins scripts/natop_prefix.json)"
  echo "   con-leche pins/ (pins.bin, the ROM's pin records): $(git -C "$(ref_dir con-leche)" diff --shortstat "$old_cl" "$new_cl" -- pins scripts/natop_prefix.json)"
  echo "   con-leche test expectations (diff-e2e.py, e2e.py): $(git -C "$(ref_dir con-leche)" diff --shortstat "$old_cl" "$new_cl" -- tests/e2e-expected.txt tests/arena-expected.txt tests/e2e tests/arena)"
  echo "== the twin-side impact (scripts/provenance.py report; full: $work/report.md, $work/report.json)"
  } | tee "$work/report.txt"
  python3 scripts/provenance.py report "$new_cr" --leche "$new_cl" --full --diffs \
    --md "$work/report.md" --json "$work/report.json" >/dev/null
  sed -n '/^## Summary/,/^## L items/p' "$work/report.md" | sed '$d' | tee -a "$work/report.txt"
  echo "   (written to $work/report.txt, report.md, report.json)"
}

bump() {
  local want="$1" nocode="${2:-}" new_cr new_cl old_cr old_cl short log
  if [[ -n "$nocode" && -n "$(git status --porcelain)" ]]; then
    echo "bump-con-ron --no-code: the worktree is not clean" >&2; exit 1
  fi
  if [[ -n "$(git status --porcelain -- lakefile.toml lake-manifest.json scripts/census-rust.tsv)" ]]; then
    echo "lakefile.toml, lake-manifest.json or scripts/census-rust.tsv has uncommitted changes; commit or stash them first" >&2; exit 1
  fi
  old_cr="$(rev_of con-ron)"; old_cl="$(rev_of con-leche)"
  ensure_ref con-ron "$old_cr"; ensure_ref con-leche "$old_cl"
  ensure_ref con-ron "$want"
  git -C "$(ref_dir con-ron)" fetch -q origin || true
  fetch_local_rev con-ron "$want"
  new_cr="$(git -C "$(ref_dir con-ron)" rev-parse --verify "$want^{commit}")"
  new_cl="$(leche_pin "$new_cr")"
  ensure_ref con-leche "$new_cl"
  short="${new_cr:0:8}"
  local work="$root/_tmp/bump-$short"
  mkdir -p "$work"
  echo "== the impact report (before anything moves)"
  report "$new_cr" | sed 's/^/   /'
  echo "== con-ron  ${old_cr:0:8} -> ${new_cr:0:8} ($(git -C "$(ref_dir con-ron)" rev-list --count "$old_cr..$new_cr") commits)"
  echo "== con-leche ${old_cl:0:8} -> ${new_cl:0:8}"
  echo "   con-ron's toolchain at the new rev: $(git -C "$(ref_dir con-ron)" show "$new_cr:proof/lean-toolchain") (ours: $(cat lean-toolchain))"
  if [[ -L .lake/packages ]]; then
    echo "== .lake/packages is the main tree's (a symlink): this worktree gets a private copy for lake update"
    local shared; shared="$(readlink -f .lake/packages)"
    rm .lake/packages
    cp -a "$shared" .lake/packages
  fi
  echo "== lake update (con-ron ${new_cr:0:8})"
  fetch_local_rev con-ron "$new_cr" .lake/packages/con-ron
  fetch_local_rev con-leche "$new_cl" .lake/packages/con-leche
  sed -i '/^name = "con-ron"$/,/^$/s|^rev = ".*"|rev = "'"$new_cr"'"|' lakefile.toml
  MATHLIB_NO_CACHE_ON_UPDATE=1 lake update con-ron 2>&1 | tail -3 | sed 's/^/   /'
  [[ "$(rev_of con-leche)" == "$new_cl" ]] || { echo "lake update took con-leche $(rev_of con-leche), con-ron pins $new_cl" >&2; exit 1; }
  check | sed 's/^/   /' || true
  local tmp; tmp="$(scratch)"
  git -C "$(ref_dir con-ron)" archive "$new_cr" crates | tar -x -C "$tmp"
  python3 scripts/census.py --rust "$tmp" | sed 's/^/   /'
  rm -rf "$tmp"
  move_revs "$old_cr" "$new_cr" "$old_cl" "$new_cl"
  if [[ -n "$nocode" ]]; then
    python3 scripts/provenance.py update --no-markers --old "$old_cr" --json "$work/provenance.json" >"$work/update.txt" || true
    echo "== what changed in the twin code we cite (with the diffs: $work/update.txt)"
    grep -E '^(CHANGED|GONE|UNRECONCILED|update) ' "$work/update.txt" | sed 's/^/   /'
    exec scripts/gates.sh --no-code HEAD
  fi
  echo "== the work queue (scripts/provenance.py update --old ${old_cr:0:8}; markers inserted)"
  python3 scripts/provenance.py update --old "$old_cr" --json "$work/provenance.json" \
    | sed 's/^/   /' || true
  echo "== changed upstream files:"
  git -C "$(ref_dir con-ron)" diff --stat "$old_cr" "$new_cr" -- proof/ConRon proof/ConRon.lean | sed 's/^/   con-ron /'
  git -C "$(ref_dir con-leche)" diff --stat "$old_cl" "$new_cl" -- ConLeche ConLeche.lean pins | sed 's/^/   con-leche /'
  log="$work/build.log"
  echo "== building (log: $log)"
  local bok=0
  timeout 5400 scripts/lake build ConAgua ConAguaAsm @con-ron/ConRonBridge >"$log" 2>&1 || bok=1
  if [[ $bok == 1 ]]; then
    echo "   build FAILED; files with errors:"
    grep -o '^error: [^:]*\.lean' "$log" | sort | uniq -c | sed 's/^/   /' || true
    echo "   (the census needs a build; fix, then run scripts/census.py)"
    exit 1
  fi
  echo "   build ok"
  echo "== the census"
  timeout 1800 python3 scripts/census.py
}

case "${1:-}" in
  --check) check ;;
  --report) [[ -n "${2:-}" ]] || { echo "usage: $0 --report <rev>" >&2; exit 2; }; report "$2" ;;
  --no-code) [[ -n "${2:-}" ]] || { echo "usage: $0 --no-code <rev>" >&2; exit 2; }; bump "$2" nocode ;;
  ""|-h|--help) sed -n '2,50p' "$0" ;;
  *) bump "$1" ;;
esac
