#!/usr/bin/env python3
"""Path-selected gates: which steps of `scripts/gates.sh` a change can affect.

One table, used by lanes (`scripts/gates.sh --changed`, in their worktree before submitting) and by
the merge queue (`scripts/mq-next.sh`, on the merge of queued branches onto master), so both run
the same steps for the same change. Master is green, so only what the delta can break is checked.

    scripts/gate_select.py [--base REV] [--head REV]   paths changed between BASE (default: the
                                                       merge-base of HEAD and master) and HEAD
                                                       (default: the working tree, uncommitted
                                                       changes included)
    scripts/gate_select.py --paths FILE|-              the changed paths, one per line
    --why                                              also print, per step, the first path that selected it

Prints the selected steps, comma-separated, in gate order (`--why`: one `step  reason` line each).

The table (first match per path; "cheap" = links, twin, modules, layering, provenance, reasons, always run):

  path                                                        steps
  lakefile.toml, lake-manifest.json, lean-toolchain,          ALL (a toolchain, dependency, twin or
    scripts/lake, scripts/gates.sh, scripts/gate_select.py    gate change: everything)
  *.md (anywhere), docs/**, LICENSE, .gitignore,              cheap
    .gitattributes, .github/**
  checker.s, pins.bin                                         build, e2e (checker.s is an input file
                                                              of ConAguaAsm; both go into ./checker);
                                                              checker.s also check-asm
  scripts/check-asm.sh, scripts/check_asm.py                  check-asm (which builds what it needs)
  main.c, Makefile, reasons.h, scripts/diff-e2e.py            e2e
  scripts/{core,loop,leaf,phaseb}_fns.{py,lean}, preloop_ws.py  build + that closure check
  scripts/shake{.py,-setup.sh,-allowlist.txt,-keep.txt}       build, shake
  scripts/checker_prog.py; ConAgua/E2E/Dump.lean,             build, checker-prog (`checker_prog.py
    ConAgua/Checker/{Sources,Entry,Prelude}.lean and the        --no-build --check`: the generator still
    generated ConAgua/Checker/{Prog,ProgTab,ProgNrt,ProgSkt,    runs and writes the committed text);
    ProgWf,Asm,AsmPart*}.lean; scripts/e2e.py                   .lean files also shake + the closures,
                                                              e2e.py also e2e
  ConAgua.lean, ConAgua/**.lean, ConAguaAsm/**                build, shake; + check-asm for the trusted
                                                              parser (ConAgua/AsmFile/**), the text
                                                              emitter (ConAgua/Compiler/{Run,Abi}) and
                                                              check-asm.sh's drivers (EmitScan,
                                                              EmitStore, WalkEmit); + the five closure checks if
                                                              the module is in the import closure of
                                                              ConAgua.Checker.Prog or of a closure's
                                                              generated file (CoreErec, LoopFns,
                                                              LeafFns, PhaseBReads, PreLoopWS,
                                                              PreLoopWSStages)
  other scripts/** (not run by a gate)                        cheap
  anything else                                               ALL (when unsure, everything)

The closure checks (`core_fns.py`, `loop_fns.py`, `leaf_fns.py`, `phaseb_fns.py`, `preloop_ws.py --check`) run
`lake env lean` against ConAgua.Checker.Prog, so they imply `build`. `e2e` is `make checker` and
`scripts/diff-e2e.py`: the binary is exactly main.c + checker.s + pins.bin (a change to L code, the
compiler or the stubs that changes the program changes checker.s, or the build's `checkerFile_eq`
fails), so these files (and reasons.h, the abort messages) decide whether the verdicts can change.
`check-asm` is `scripts/check-asm.sh`: `as` + `objdump` encode every instruction of checker.s (and of
the three small emitted programs) the way Kraken's semantics reads its text (a trusted-base check);
about 10 s once built. Kraken's printer itself is a dependency (lake-manifest.json: ALL).
`asm-file` is `scripts/asm_file.py --check`: checker.s and pins.bin are what the generators print.

    scripts/gate_select.py --no-code [--base REV]      the steps of a twin sync that changes no code

`--no-code` (`scripts/gates.sh --no-code`; PLAN.md, "A sync without code changes") first tests that the
change since BASE is only: the revisions of con-ron and con-leche in lakefile.toml and lake-manifest.json;
comments in .lean files (the expected text of a `#guard_msgs` counts as code); documents, census-rust.tsv
and overview-links-expected.txt. Anything else, untracked files included: it names the files and exits 1.
Then checker.s, pins.bin, main.c and reasons.h are the base's, and the steps in NO_CODE_SKIPS cannot
change their result, because they do not read the twin:
  check-asm                 reads checker.s, Kraken and the assembler
  the closures, checker-prog  read our L functions; `build` proves that these still compile to checker.s
All others stay: the twin's statements (build, with the axiom guards), its modules and deprecations
(shake, warnings), its messages (reasons), its pins (asm-file), its text (provenance, --strict) and
con-leche's fixtures and expected verdicts (e2e: seconds) can have changed.

`warnings` (scripts/lean_warnings.py: the Lean warnings of the .lean files changed since the base, from
the build's traces and the log store beside the cache) goes with every selection of `build`.
"""
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CHEAP = ["links", "twin", "modules", "layering", "provenance", "reasons"]
CLOSURES = ["core-fns", "loop-fns", "leaf-fns", "phaseb-fns", "preloop-ws"]
ORDER = CHEAP + ["build", "warnings", "asm-file", "check-asm", "shake"] + CLOSURES + ["checker-prog", "e2e"]

ALL_EXACT = {"lakefile.toml", "lake-manifest.json", "lean-toolchain", "scripts/lake",
             "scripts/gates.sh", "scripts/gate_select.py"}
CHEAP_EXACT = {"LICENSE", ".gitignore", ".gitattributes"}
E2E_EXACT = {"main.c", "Makefile", "reasons.h", "scripts/diff-e2e.py", "scripts/e2e.py"}
CLOSURE_SCRIPTS = {
    "scripts/core_fns.py": "core-fns", "scripts/core_fns.lean": "core-fns",
    "scripts/loop_fns.py": "loop-fns", "scripts/loop_fns.lean": "loop-fns",
    "scripts/leaf_fns.py": "leaf-fns", "scripts/leaf_fns.lean": "leaf-fns",
    "scripts/phaseb_fns.py": "phaseb-fns", "scripts/phaseb_fns.lean": "phaseb-fns",
    "scripts/preloop_ws.py": "preloop-ws",
}
# `scripts/checker_prog.py --no-build --check`: the generator, its inputs' readers and its outputs
PROG_GEN = re.compile(r"^(scripts/checker_prog\.py|ConAgua/E2E/Dump\.lean|"
                      r"ConAgua/Checker/(Sources|Entry|Prelude|Prog|ProgTab|ProgNrt|ProgSkt|ProgWf|Asm|AsmPart\d+)\.lean)$")
CHECK_ASM_FILES = {"scripts/check-asm.sh", "scripts/check_asm.py"}
# the trusted parser, the text emitter and check-asm.sh's emitter drivers
CHECK_ASM_LEAN = re.compile(r"^ConAgua/(AsmFile/.*|Compiler/(Run|Abi|EmitScan)|Arena/(EmitStore|WalkEmit))\.lean$")
SHAKE_FILES = {"scripts/shake.py", "scripts/shake-setup.sh", "scripts/shake-allowlist.txt",
               "scripts/shake-keep.txt"}
# the closure checks read checkerProg (ConAgua.Checker.Prog) and rewrite these files
CLOSURE_ROOTS = ["ConAgua.Checker.Prog", "ConAgua.Arena.CoreErec", "ConAgua.Arena.LoopFns",
                 "ConAgua.Arena.LeafFns", "ConAgua.Checker.PhaseBReads", "ConAgua.Checker.PreLoopWS",
                 "ConAgua.Checker.PreLoopWSStages"]
IMP = re.compile(r"^(?:public |private )?(?:meta )?import (?:all )?(ConAgua[\w.]*)", re.M)


def module_of(path):
    return path[:-len(".lean")].replace("/", ".") if path.endswith(".lean") else None


_closure = {}


def closure_modules(root):
    """The ConAgua modules the closure checks' inputs import, transitively (from the files in `root`)."""
    if root not in _closure:
        seen, stack = set(), list(CLOSURE_ROOTS)
        while stack:
            m = stack.pop()
            if m in seen:
                continue
            p = os.path.join(root, m.replace(".", "/") + ".lean")
            if not os.path.isfile(p):
                continue
            seen.add(m)
            stack += IMP.findall(open(p, encoding="utf-8", errors="replace").read())
        _closure[root] = seen
    return _closure[root]


def classify(path, root):
    """The steps (beyond the cheap ones) a change to `path` selects; {"ALL"} for everything."""
    top = path.split("/")[0]
    if path in ALL_EXACT:
        return {"ALL"}
    if path.endswith(".md") or path in CHEAP_EXACT or top in ("docs", ".github"):
        return set()
    if path == "checker.s":
        return {"build", "check-asm", "e2e"}
    if path == "pins.bin":
        return {"build", "e2e"}
    if path in CHECK_ASM_FILES:
        return {"check-asm"}
    if path == "scripts/e2e.py":
        return {"build", "checker-prog", "e2e"}  # `dump_sets`, the generator's dump
    if path in E2E_EXACT:
        return {"e2e"}
    if PROG_GEN.match(path):
        return {"build", "shake", "checker-prog", *CLOSURES} if path.endswith(".lean") else {"build", "checker-prog"}
    if path in CLOSURE_SCRIPTS:
        return {"build", CLOSURE_SCRIPTS[path]}
    if path in SHAKE_FILES:
        return {"build", "shake"}
    if path == "ConAgua.lean" or (top == "ConAgua" and path.endswith(".lean")) or top == "ConAguaAsm":
        m = module_of(path)
        steps = {"build", "shake"} | ({"check-asm"} if CHECK_ASM_LEAN.match(path) else set())
        if m and m in closure_modules(root):
            return steps | set(CLOSURES)
        return steps
    if top == "scripts":
        return set()
    return {"ALL"}


def select(paths, root=ROOT):
    """[(step, reason)] in gate order."""
    why = {s: "always" for s in CHEAP}
    for p in paths:
        for s in sorted(classify(p, root)):
            if s == "ALL":
                for t in ORDER:
                    why.setdefault(t, p)
            else:
                why.setdefault(s, p)
    if "build" in why:
        why.setdefault("warnings", why["build"])
    return [(s, why[s]) for s in ORDER if s in why]


def changed_paths(base=None, head=None, cwd=ROOT):
    def git(*a):
        return subprocess.run(["git", "-C", cwd, *a], check=True, capture_output=True, text=True).stdout
    if base is None:
        base = git("merge-base", head or "HEAD", "master").strip()
    out = git("diff", "--name-only", base, *([head] if head else []))
    return [l for l in out.splitlines() if l]


NO_CODE_SKIPS = {"check-asm", *CLOSURES, "checker-prog"}
NO_CODE_FILES = {"scripts/census-rust.tsv", "scripts/overview-links-expected.txt"}


def without_comments(path, text):
    """`text` without what a sync that changes no code may change in `path`."""
    if path.endswith(".lean"):
        import provenance
        text = re.sub(r"/--((?:(?!-/).)*)-/(\s*#guard_msgs)", lambda m: json.dumps(m[1]) + m[2], text, flags=re.S)
        text = re.sub(r"""'\\?"'""", "'quote'", text)  # the character, which opens no string
        return provenance.strip_comments(text.split("\n"))
    if path == "lakefile.toml":
        return re.sub(r'(name = "con-ron"\ngit = "[^"\n]*"\nrev = )"\w+"', r"\1", text)
    if path == "lake-manifest.json":
        m = json.loads(text)
        for p in m["packages"]:
            if p["name"].strip("«»") in ("con-ron", "con-leche"):
                p.pop("rev"), p.pop("inputRev")
        return m
    return text


def code_changes(base=None, root=ROOT):
    """The files whose change since `base` is more than a twin sync without code changes makes."""
    def git(*a):
        return subprocess.run(["git", "-C", root, *a], capture_output=True, text=True)
    base = base or git("merge-base", "HEAD", "master").stdout.strip()
    out = []
    for p in changed_paths(base, cwd=root) + git("ls-files", "--others", "--exclude-standard").stdout.splitlines():
        if p.endswith(".md") or p.startswith("docs/") or p in NO_CODE_FILES:
            continue
        old, new = git("show", f"{base}:{p}"), os.path.join(root, p)
        if (old.returncode != 0 or not os.path.isfile(new)
                or without_comments(p, old.stdout) != without_comments(p, open(new, encoding="utf-8").read())):
            out.append(p)
    return out


def main():
    args = sys.argv[1:]
    if "--no-code" in args:
        args.remove("--no-code")
        bad = code_changes(args[1] if args[:1] == ["--base"] else None)
        if bad:
            sys.exit("not a sync without code changes (use scripts/gates.sh --all):\n  " + "\n  ".join(bad))
        print(",".join(s for s in ORDER if s not in NO_CODE_SKIPS))
        return
    why = "--why" in args
    args = [a for a in args if a != "--why"]
    opts = dict(zip(args[::2], args[1::2]))
    if "--paths" in opts:
        f = sys.stdin if opts["--paths"] == "-" else open(opts["--paths"])
        paths = [l.strip() for l in f if l.strip()]
    else:
        paths = changed_paths(opts.get("--base"), opts.get("--head"))
    sel = select(paths)
    if why:
        for s, r in sel:
            print(f"{s:12s} {r}")
    else:
        print(",".join(s for s, _ in sel))


if __name__ == "__main__":
    main()
