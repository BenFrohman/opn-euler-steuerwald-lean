#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.
"""Regenerate truth-gate.lock.json from Opn/Semantics.lean and the paper.

Run only when the author has approved a change to a locked statement (TRUTH_GATE.md). Never run it
to make a red gate green: a hash mismatch means a statement or the paper changed.
"""
import hashlib, json, re, subprocess, sys

SEM_PATH = "Opn/Semantics.lean"
PAPER = "docs/opn_formalization_preprint.tex"
# id, Lean theorem (fully qualified), public locked theorem, paper label
ENTRIES = [
    ("cyclotomic", "prime_dvd_cyclotomic", "prime_dvd_cyclotomic_locked", "thm:cyclotomic"),
    ("euler", "Opn.euler_form_of_odd_perfect", "euler_form_of_odd_perfect_locked", "thm:euler"),
    ("steuerwald", "steuerwald", "steuerwald_locked", "thm:steuerwald"),
    ("steuerwald1937", "Opn.steuerwald_1937", "steuerwald_1937_locked", "thm:steuerwald1937"),
    ("fourth", "Opn.exists_prime_pow_four_dvd_of_odd_perfect", "exists_prime_pow_four_dvd_of_odd_perfect_locked", "cor:fourth"),
    ("bounded", "Opn.no_odd_perfect_le_1000000", "no_odd_perfect_le_1000000_locked", "thm:bounded"),
    ("bounded_isoddperfect", "Opn.not_isOddPerfect_le_1000000", "not_isOddPerfect_le_1000000_locked", "cor:bounded"),
]
NOTES = {
    "cyclotomic": "Proved outright. A prime l dividing 1 + q + ... + q^(r-1) (r, q, l prime) is r or 1 mod r.",
    "euler": "Proved outright. Every odd perfect number is p^a m^2 with p prime, p = a = 1 mod 4, gcd(p, m) = 1 (classical, not new).",
    "steuerwald": "Proved outright. The Euler form is an explicit hypothesis, as in the paper: not every ordinary prime has exponent exactly 2.",
    "steuerwald1937": "Proved outright. No odd perfect number is p^a q_1^2 ... q_k^2 (Euler conditions on p, a; q_i distinct odd primes != p).",
    "fourth": "Proved outright, from Euler's theorem and Steuerwald: every odd perfect number is divisible by q^4 for some odd prime q.",
    "bounded": "Proved outright: no integer n <= 1,000,000 is both odd and perfect (Nat.Perfect). Bounded elimination only; general existence remains open.",
    "bounded_isoddperfect": "Proved outright: no integer n <= 1,000,000 satisfies IsOddPerfect. Bounded elimination only; general existence remains open.",
}
sha = lambda b: hashlib.sha256(b).hexdigest()
sem = open(SEM_PATH, encoding="utf-8").read()


def block(kind, name):
    m = re.search(r"^(%s %s\b.*?)(?=^\S|\Z)" % (kind, re.escape(name)), sem, re.S | re.M)
    if not m:
        sys.exit("missing %s %s" % (kind, name))
    return m.group(1).rstrip() + "\n"


def quotes(i):
    m = re.search(r"/--((?:(?!-/).)*?)-/\s*\ndef paper_claim_%s\b" % i, sem, re.S)
    return re.findall(r'@quote: "(.*)"', m.group(1))


region = re.search(r"-- BEGIN PAPER TRANSCRIPTION\n(.*?)-- END PAPER TRANSCRIPTION", sem, re.S).group(1)
try:
    commit = subprocess.check_output(["git", "rev-parse", "HEAD"]).decode().strip()
except Exception:
    commit = "unknown"
lock = {
    "schema": 2,
    "repo": "BenFrohman/opn-euler-steuerwald-lean",
    "toolchain": open("lean-toolchain").read().strip(),
    "semantics": SEM_PATH,
    "generatedAtCommit": commit,
    "approval": {
        "status": "APPROVED",
        "approver": "Benjamin Stanley Frohman (ORCID 0009-0006-7068-3718)",
        "approvedBy": "Benjamin Stanley Frohman",
        "approvedAt": "2026-12-09 23:30 CT",
        "quotes": [
          "Ok approved then. Thanks. (2026-12-09 23:30 CT; threaded reply to the request for his sign-off on the 5 transcriptions)",
          "100% agree (2026-12-09 23:31 CT; threaded reply to the message ending 'To publish it, I still need your typed sign-off on its 5 transcriptions.')"
        ],
        "scope": "All 5 lock entries (cyclotomic, euler, steuerwald, steuerwald1937, fourth): the paper_claim transcriptions in Opn/Semantics.lean",
        "note": "Approved by Benjamin Stanley Frohman in his own typed words on 2026-12-09: \"Ok approved then. Thanks.\" at 23:30 CT and \"100% agree\" at 23:31 CT, each a threaded reply to a request for his sign-off on these 5 transcriptions. The approval covers the transcriptions only: the kernel certifies that the Lean development inhabits the locked, independently transcribed statements; it cannot check that a transcription says what the author meant. No statement, quote, paper_claim or hash changed when this approval was recorded. The existence of an odd perfect number remains open."
    },
    "standard_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "paper": {"path": PAPER, "sha256": sha(open(PAPER, "rb").read())},
    "open": {
        "ExistenceOfOddPerfectNumber": "OPEN. Not proved, not refuted, not assumed anywhere. No theorem here says an odd perfect number exists or does not exist.",
        "note": "Ochem-Rao (2012, an odd perfect number exceeds 10^1500) is cited in the paper and is not formalized.",
    },
    "transcriptionRegionSha256": sha(region.encode()),
    "entries": [],
}
for i, full, pub, label in ENTRIES:
    lock["entries"].append({
        "id": i, "approval": "APPROVED", "leanTheorem": full, "publicTheorem": "Opn.Semantics." + pub,
        "paperLabel": label, "status": NOTES[i], "quotes": quotes(i),
        "paperClaimSha256": sha(block("def", "paper_claim_" + i).encode()),
        "formalClaimSha256": sha(block("def", "formal_claim_" + i).encode()),
        "correspondenceSha256": sha(block("theorem", "intended_correspondence_" + i).encode()),
        "publicTheoremSha256": sha(block("theorem", pub).encode()),
    })
with open("truth-gate.lock.json", "w", encoding="utf-8") as f:
    json.dump(lock, f, indent=2, ensure_ascii=False)
    f.write("\n")
print("wrote truth-gate.lock.json with %d entries" % len(lock["entries"]))
