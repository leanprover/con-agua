#!/usr/bin/env python3
"""The import fence between the backend-independent tree and the x64 backend.

The L side (L's syntax and semantics, the program table and its layout, the programs written in L
and their proofs) must be usable without the x64 compiler, the hand-written x64 bodies, the
assembler-file checks or Kraken. This script checks that no module of the L side imports a module
of the backend, directly or transitively, through any kind of import (`public`, private, `meta`,
`import all`).

The backend's roots: `ConAgua.Compiler.*`, `ConAgua.AsmEsc.*`, `ConAgua.AsmFile.*`, `ConAguaAsm.*`
and Kraken (`Kraken.*`). Further modules that belong to the backend (they state or prove something
about the compiled code: the final theorems, the compiled code as a literal, the hand-written
bodies' table, the emitted-assembly tests and benchmarks) are listed in
scripts/layering-backend.txt, one module name or prefix pattern (`ConAgua.Final.*`) per line, `#`
comments. Every module not matched there
is on the L side.

Exit 1, listing each L-side module that reaches the backend with one import path to it, or each
pattern of scripts/layering-backend.txt that matches no module that reaches the backend (stale:
remove it, the modules it names are L-side now). The dependencies (con-ron, con-leche) are not checked.

    scripts/layering.py           check
    scripts/layering.py --why M   print the import path from module M to the backend
"""
import os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(ROOT)
ROOTS = ('ConAgua.Compiler.', 'ConAgua.AsmEsc.', 'ConAgua.AsmFile.', 'ConAguaAsm.', 'Kraken.')
IMP = re.compile(r'^(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)', re.M)

mods = {}
for top in ('ConAgua', 'ConAguaAsm'):
    for d, _, fs in os.walk(top):
        for f in fs:
            if f.endswith('.lean'):
                p = os.path.join(d, f)
                mods[p[:-5].replace('/', '.')] = IMP.findall(open(p, encoding='utf8').read())

pats = []
for line in open('scripts/layering-backend.txt', encoding='utf8'):
    line = line.split('#', 1)[0].strip()
    if line:
        pats.append(line)

def matches(pat, m):
    return m.startswith(pat[:-1]) if pat.endswith('*') else m == pat

def root(m):
    return m.startswith(ROOTS)

def backend(m):
    return root(m) or any(matches(p, m) for p in pats)

path = {}
def to_root(m):
    """An import path from m to a backend root, or None."""
    if m in path:
        return path[m]
    path[m] = None
    if root(m):
        path[m] = [m]
        return path[m]
    for i in mods.get(m, []):
        r = to_root(i)
        if r:
            path[m] = [m] + r
            return path[m]
    return None

sys.setrecursionlimit(100000)
if len(sys.argv) == 3 and sys.argv[1] == '--why':
    r = to_root(sys.argv[2])
    print(' -> '.join(r) if r else f'{sys.argv[2]} does not reach the backend')
    sys.exit(0)

bad = [(m, to_root(m)) for m in sorted(mods) if not backend(m) and to_root(m)]
stale = [p for p in pats if not any(matches(p, m) and to_root(m) for m in mods)]
if bad:
    print(f'LAYERING FAIL: {len(bad)} L-side module(s) reach the backend:')
    for m, r in bad:
        print(f'    {m}: ' + ' -> '.join(r[1:]))
    print('    Import the L-side module that holds what is used (move it there if it is L-level),\n'
          '    or, if the module is about the compiled code, list it in scripts/layering-backend.txt.')
if stale:
    print(f'LAYERING FAIL: {len(stale)} pattern(s) of scripts/layering-backend.txt match no module that reaches the backend (delete them):')
    for p in stale:
        print(f'    {p}')
if bad or stale:
    sys.exit(1)
n = sum(1 for m in mods if not backend(m))
print(f'layering: ok ({n} L-side modules, {len(mods) - n} backend modules)')
