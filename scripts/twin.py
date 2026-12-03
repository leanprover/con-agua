#!/usr/bin/env python3
"""The twin's revisions and sources: con-ron (its `proof/` package) and the con-leche it pins are Lake
dependencies (`lakefile.toml`); `lake-manifest.json` is the one record of their revisions.

    python3 scripts/twin.py rev con-ron|con-leche     the revision the manifest pins
    python3 scripts/twin.py dir con-ron|con-leche     the source directory Lake checked out (con-ron's
                                                      `proof/`, con-leche's root), under .lake/packages
    python3 scripts/twin.py url con-ron|con-leche     the git URL the manifest names

As a module: `rev(repo)`, `src_dir(repo)`, `url(repo)` (paths relative to the checkout `root`, default
this one).
"""
import json
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPOS = ("con-ron", "con-leche")
# A citation's path is relative to this directory of the repository (con-ron's Lean package is `proof/`).
SUBDIR = {"con-ron": "proof", "con-leche": ""}


def _entry(repo, root=ROOT):
    with open(os.path.join(root, "lake-manifest.json"), encoding="utf-8") as f:
        man = json.load(f)
    for p in man["packages"]:
        if p["name"].strip("«»") == repo:
            return p
    sys.exit(f"lake-manifest.json has no package {repo}")


def rev(repo, root=ROOT):
    return _entry(repo, root)["rev"]


def url(repo, root=ROOT):
    return _entry(repo, root)["url"]


def src_dir(repo, root=ROOT):
    """The checked-out sources of `repo` (Lake materialises them at the first build or `lake update`)."""
    d = os.path.join(root, ".lake", "packages", repo)
    return os.path.join(d, SUBDIR[repo]) if SUBDIR[repo] else d


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] not in ("rev", "dir", "url") or sys.argv[2] not in REPOS:
        sys.exit(__doc__)
    print({"rev": rev, "dir": src_dir, "url": url}[sys.argv[1]](sys.argv[2]))
