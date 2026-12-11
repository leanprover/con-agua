#!/usr/bin/env python3
"""Regenerate `coreFns` in ConAgua/Arena/CoreErec.lean: the call closure of `coreRoots` in
`checkerProg` (DESIGN.md, lane whnf3, "The record pool from the program text"). Needs
ConAgua.Checker.Prog built. Usage: scripts/core_fns.py [--check]"""
import os, re, subprocess, sys
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# Refuse stale oleans: right after checker_prog.py the old `Prog` olean would give an old list.
_r = subprocess.run([os.path.join(ROOT, "scripts", "lake"), "build", "--no-build", "ConAgua.Checker.Prog"],
                    cwd=ROOT, capture_output=True, text=True)
if _r.returncode != 0:
    sys.exit("ConAgua.Checker.Prog is out of date: run `scripts/lake build ConAgua.Checker.Prog` first\n" + _r.stdout[-800:])
out = subprocess.run([os.path.join(ROOT, "scripts", "lake"), "env", "lean", "scripts/core_fns.lean"],
                     cwd=ROOT, capture_output=True, text=True)
fns = [l[3:].strip() for l in out.stdout.splitlines() if l.startswith("FN ")]
if not fns:
    sys.exit("no output:\n" + out.stdout + out.stderr)
lines, cur = [], "  "
for f in fns:
    t = '"%s", ' % f
    if len(cur) + len(t) > 100:
        lines.append(cur.rstrip()); cur = "  "
    cur += t
lines.append(cur.rstrip().rstrip(","))
p = os.path.join(ROOT, "ConAgua", "Arena", "CoreErec.lean")
s = open(p).read()
# The list's closing bracket may end its last line or stand alone; no match is an error (lane
# ronsync17: the form changed in ronsync15 and the substitution had silently done nothing since).
new, k = re.subn(r"(def coreFns : List FnName := \[\n).*?(\n?\])", lambda m: m.group(1) + "\n".join(lines) + m.group(2), s, count=1, flags=re.S)
if k != 1:
    sys.exit("core_fns.py: `def coreFns : List FnName := [` not found in " + p)
new = re.sub(r"(closure of `coreRoots` in `checkerProg`, a literal list, )\d+( functions)", lambda m: m.group(1) + str(len(fns)) + m.group(2), new)
if "--check" in sys.argv:
    sys.exit(0 if new == s else "coreFns is stale: run scripts/core_fns.py")
open(p, "w").write(new)
print(len(fns), "functions")
