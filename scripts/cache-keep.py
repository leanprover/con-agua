#!/usr/bin/env python3
"""scripts/cache-keep.py MAIN — rebuild the shared Lake cache as master's entries only.

Live artifacts are those named by the `outputs` of MAIN's `.lake/build/**.trace` files (master, just
built); an output mapping is kept when every artifact it names is live.  Everything is hardlinked
into `<cache>.new`, which is then swapped in, and the old cache is deleted.  Run only from
scripts/cache-reset.sh (landing lock held, no build running)."""
import json, os, shutil, sys

if len(sys.argv) != 2:
    sys.exit("usage: cache-keep.py MAIN_CHECKOUT")
root = sys.argv[1]
cache = os.path.realpath(os.path.join(root, "_tmp", "lake-cache-v2"))
new, old = cache + ".new", cache + ".old"


def strings(x):
    if isinstance(x, str):
        yield x
    elif isinstance(x, list):
        for y in x:
            yield from strings(y)
    elif isinstance(x, dict):
        for y in x.values():
            yield from strings(y)


live = set()
for dp, _, fs in os.walk(os.path.join(root, ".lake", "build")):
    for f in fs:
        if f.endswith(".trace"):
            try:
                live.update(strings(json.load(open(os.path.join(dp, f))).get("outputs")))
            except Exception:
                pass
arts = os.path.join(cache, "artifacts")
live = {a for a in live if os.path.exists(os.path.join(arts, a))}
if not live:
    sys.exit("cache-keep: no live artifacts found (is master built?); nothing changed")
shutil.rmtree(new, ignore_errors=True)
os.makedirs(os.path.join(new, "artifacts"))
for a in live:
    os.link(os.path.join(arts, a), os.path.join(new, "artifacts", a))
kept = 0
for dp, _, fs in os.walk(os.path.join(cache, "outputs")):
    for f in fs:
        p = os.path.join(dp, f)
        try:
            names = [x for x in strings(json.load(open(p)).get("data")) if "." in x]
        except Exception:
            continue
        if names and all(x in live for x in names):
            q = os.path.join(new, os.path.relpath(p, cache))
            os.makedirs(os.path.dirname(q), exist_ok=True)
            os.link(p, q)
            kept += 1
for x in os.listdir(cache):  # anything else at the top level (config, the log store) is copied as is
    if x not in ("artifacts", "outputs"):
        s = os.path.join(cache, x)
        (shutil.copytree if os.path.isdir(s) else shutil.copy2)(s, os.path.join(new, x))
os.rename(cache, old)
os.rename(new, cache)
shutil.rmtree(old)
print(f"cache-keep: kept {len(live)} artifacts and {kept} output mappings (master's)")
