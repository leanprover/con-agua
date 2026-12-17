#!/usr/bin/env bash
# scripts/cache-reset.sh — shrink the shared Lake cache (_tmp/lake-cache-v2) to master's entries.
# Coordinator only, at a quiet point (PLAN.md, the sync's "after landing" step): builds master in the
# main checkout (cache hits, so fast), then scripts/cache-keep.py keeps exactly the artifacts and
# output mappings that build uses, by hardlinks; nothing is rebuilt.  Refuses while lake or lean runs
# in one of this repository's checkouts (CACHE_RESET_ANYWAY=1 skips that check).
set -euo pipefail
root="$(git -C "$(dirname "$0")/.." rev-parse --show-toplevel)"
# the main checkout is the first worktree (as in scripts/land.sh)
main="$(git -C "$root" worktree list --porcelain | awk 'NR==1{print $2}')"
t="$main/_tmp"
if [ -z "${CACHE_RESET_ANYWAY:-}" ]; then
  busy=""
  for d in /proc/[0-9]*; do
    e="$(readlink "$d/exe" 2>/dev/null)" || continue
    case "$e" in */bin/lake|*/bin/lean) ;; *) continue;; esac
    c="$(readlink "$d/cwd" 2>/dev/null)" || continue
    case "$c/" in "$main"/*) busy="$busy ${d#/proc/}";; esac
  done
  if [ -n "$busy" ]; then echo "cache-reset: refused, lake/lean running in this repository (pids:$busy)"; exit 3; fi
fi
exec 9>"$t/land.lock"; flock -w 600 9 || { echo "cache-reset: landing lock busy"; exit 3; }
echo "cache-reset: cache $(du -sh "$t/lake-cache-v2/" | cut -f1) before"
cd "$main"
[ "$(git rev-parse HEAD)" = "$(git rev-parse master)" ] && [ -z "$(git status --porcelain --untracked-files=no)" ] \
  || { echo "cache-reset: main checkout is not a clean master"; exit 1; }
LAKE_NICE=0 timeout 3600 scripts/lake build > "$t/cache-reset.log" 2>&1 \
  || { echo "cache-reset: master build FAILED (see _tmp/cache-reset.log)"; exit 1; }
python3 "$main/scripts/cache-keep.py" "$main"
rm -rf "$t/lake-stage"
echo "cache-reset: cache $(du -sh "$t/lake-cache-v2/" | cut -f1) after, master $(git rev-parse --short master)"
