#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.
"""Fails unless every \\lean{Name} in the paper is declared (theorem/lemma/def/structure) in the Lean
sources of this repository, and the paper's tex sha256 equals the one pinned in truth-gate.lock.json."""
import hashlib, json, os, re, sys
lock = json.load(open("truth-gate.lock.json", encoding="utf-8"))
path, want = lock["paper"]["path"], lock["paper"]["sha256"]
got = hashlib.sha256(open(path, "rb").read()).hexdigest()
print("lock:", path, want)
print("file:", path, got)
if got != want:
    sys.exit("FAIL: tex sha256 does not match the lock")
tex = open(path, encoding="utf-8").read()
names = sorted(set(re.findall(r"\\lean\{([^}]*)\}", tex)))
src = "".join(open(os.path.join(d, f), encoding="utf-8").read()
              for d, _, fs in os.walk("Opn") for f in fs if f.endswith(".lean"))
bad = [n for n in names
       if not re.search(r"^(theorem|lemma|def|structure)\s+%s\b" % re.escape(n.split(".")[-1]), src, re.M)]
for n in names:
    print(("MISSING " if n in bad else "ok      ") + n)
if not names or bad:
    sys.exit("FAIL: %d Lean names in the paper are not declared in this repository" % len(bad))
print("OK: %d Lean names in the paper, all declared; tex sha256 matches the lock" % len(names))
