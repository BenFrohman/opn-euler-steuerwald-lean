# TRUTH GATE: read this first

Author: Benjamin Stanley Frohman (ORCID 0009-0006-7068-3718). This file is the root instruction for every
person and every automated agent that touches this repository. **Nothing from this repository is published,
released, deposited on Zenodo, cited or claimed unless the `Truth Gate` check is green on the exact commit
being cited.**

## The vacuity trap

A paper states its claim in mathematical English. Lean can check `formal_claim ↔ paper_claim` only once
`paper_claim` is itself written in Lean. If `paper_claim` were defined to be `formal_claim`, or unfolded to
it, or aliased it, `intended_correspondence` would be `Iff.rfl`: it would prove nothing, and the gate would
pass anything. That is forbidden.

## The lock

`Opn/Semantics.lean` holds, **for every numbered theorem or corollary of
`docs/opn_formalization_preprint.tex` whose header names a Lean declaration** (5 entries):

| id | Lean theorem | what the paper says |
| :--- | :--- | :--- |
| `cyclotomic` | `prime_dvd_cyclotomic` | a prime `ℓ` dividing `1 + q + ⋯ + q^(r-1)` (`r`, `q` prime) is `r` or `≡ 1 (mod r)` |
| `euler` | `Opn.euler_form_of_odd_perfect` | every odd perfect number is `p^α m²`, `p` prime, `p ≡ α ≡ 1 (mod 4)`, `gcd(p, m) = 1` |
| `steuerwald` | `steuerwald` | for an odd perfect number in Euler form, not every prime `q ∣ m` has exponent exactly 2 in `n` (Euler form is an explicit hypothesis) |
| `steuerwald1937` | `Opn.steuerwald_1937` | no odd perfect number is `p^α q₁² ⋯ q_k²` with `p ≡ α ≡ 1 (mod 4)` and `q_i` distinct odd primes `≠ p` |
| `fourth` | `Opn.exists_prime_pow_four_dvd_of_odd_perfect` | every odd perfect number is divisible by `q⁴` for some odd prime `q` |

Each entry consists of

* `paper_claim_<id>`: an independent transcription of what the paper says. Its doc comment carries the
  quote(s) verbatim from the paper, the paper path and its sha256. It is written in Mathlib vocabulary only
  (natural numbers, `Nat.Prime`, `Nat.divisors`, `Nat.ModEq`, `padicValNat`, `Finset.sum`, `Finset.prod`, `∣`)
  inside the `PAPER TRANSCRIPTION` region: "odd perfect" is written out as `n` odd, `0 < n` and the sum of the
  divisors equal to `2 n`; the Euler form is an existential statement; `Φ_r(q)` is written out as
  `1 + q + ⋯ + q^(r-1)`; exponents are `padicValNat`. It never mentions a constant of the development
  (`Opn.*`, `IsOddPerfect`, `EulerForm`, `steuerwald`, …) or `formal_claim`;
* `formal_claim_<id>`: the statement of the Lean theorem;
* `intended_correspondence_<id> : formal_claim_<id> ↔ paper_claim_<id>`, proved in both directions (never
  `Iff.rfl`, `rfl` or `id`);
* the public theorem `<name>_locked : paper_claim_<id>`, obtained only as `(intended_correspondence_<id>).mp`
  of the Lean theorem.

No locked statement is conditional on an unproved statement. `steuerwald` has `EulerForm n` as an explicit
hypothesis, exactly as the paper states it. The existence of an odd perfect number is **open**; it is not a
theorem here, nothing assumes it, and the repository declares no `axiom`.

`truth-gate.lock.json` records the paper sha256, the sha256 of every statement and proof block, the
transcription region and the quotes. Changing a locked statement needs the author's explicit approval and a
new lock (`python3 scripts/make-lock.py`) in the same pull request. Never edit `Semantics.lean` or the lock to
make the gate pass: a mismatch stays red and is reported.

## What `scripts/verify-lock.sh` rejects

* a missing lock or semantics file; a `paper_claim` that mentions the development's constants or
  `formal_claim`, or whose text equals the formal statement's text;
* a correspondence proved by `rfl`/`Iff.rfl`/`Iff.refl`/`id`, or not proved in both directions; a public
  theorem not obtained via `.mp` of the Lean theorem; a Lean theorem that is not in the source;
* a quote that is not verbatim in the paper and in `Semantics.lean`; a paper or hash mismatch;
* a Lean-named theorem/corollary/proposition/lemma of the paper with no lock entry, or a lock entry that the
  paper does not state;
* `sorry`, `admit`, `native_decide` or a custom `axiom` in any tracked `.lean` file; a failed `lake build`;
* any locked theorem or correspondence whose `#print axioms` is not a subset of `propext`,
  `Classical.choice`, `Quot.sound`, or that has `sorryAx`.

There are no skip lists and no swallowed failures (`scripts/check_no_skips.py` guards this).

The `Paper PDF` workflow builds `docs/opn_formalization_preprint.tex` with Tectonic only if its sha256 equals
the one pinned in `truth-gate.lock.json`, and uploads the PDF as the artifact `paper-pdf`.

## Approval status

Every `paper_claim` transcription is **APPROVED** by Benjamin Stanley Frohman, who signed off in his own
typed words on 2026-12-09 with "Ok approved then. Thanks." at 23:30 CT and "100% agree" at 23:31 CT, each a
threaded reply to a request for his sign-off on these 5 transcriptions (`truth-gate.lock.json`, field `approval`,
and the `approval` field of every entry; scope: all 5 lock entries cyclotomic, euler, steuerwald,
steuerwald1937, fourth). The kernel certifies only that the Lean development proves the locked, independently
transcribed statements; it cannot check that a transcription says what the author meant.
A change to a locked statement needs the author's explicit approval again and a new lock.

## Rule for new theorems

A theorem added to the package and stated in the paper with its Lean name gets its lock entry in the same pull
request (the gate fails otherwise).
