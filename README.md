# Odd Perfect Numbers: Euler Form, Steuerwald, and Cyclotomic Lemmas

[![Lean CI](https://github.com/BenFrohman/opn-euler-steuerwald-lean/actions/workflows/lean-ci.yml/badge.svg?branch=main)](https://github.com/BenFrohman/opn-euler-steuerwald-lean/actions/workflows/lean-ci.yml) [![Truth Gate](https://github.com/BenFrohman/opn-euler-steuerwald-lean/actions/workflows/truth-gate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/opn-euler-steuerwald-lean/actions/workflows/truth-gate.yml) [![Kernel certificate](https://github.com/BenFrohman/opn-euler-steuerwald-lean/actions/workflows/kernel-certificate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/opn-euler-steuerwald-lean/actions/workflows/kernel-certificate.yml) [![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE) [![Paper: CC BY 4.0](https://img.shields.io/badge/Paper-CC%20BY%204.0-lightgrey.svg)](LICENSE-paper) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-brightgreen.svg)](https://orcid.org/0009-0006-7068-3718)

Author: [Benjamin Stanley Frohman](https://orcid.org/0009-0006-7068-3718) (ORCID 0009-0006-7068-3718), Independent Researcher, Texas, United States.
Lean code: [Apache-2.0](LICENSE). Paper (`docs/opn_formalization_preprint.tex`): [CC BY 4.0](LICENSE-paper). See [NOTICE](NOTICE) and [CITATION.cff](CITATION.cff).

Lean 4 + Mathlib formalization of classical necessary conditions on odd perfect numbers.

Paper: [10.5281/zenodo.25035963](https://doi.org/10.5281/zenodo.25035963) (v1.0.1, December 10, 2026), whose PDF is built from this repository at commit `6343356`.

## What Lean proves

All of the following are proved with no `sorry`, using only the standard axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- `prime_dvd_cyclotomic`: a prime `ℓ` dividing `Φ_r(q)` (`r`, `q` prime) is `r` or `≡ 1 (mod r)`.
- `Opn.euler_form_of_odd_perfect`: **Euler's theorem.** Every odd perfect number `N` is `p^α m²` with `p`
  prime, `p ≡ α ≡ 1 (mod 4)` and `gcd(p, m) = 1` (stated as `Nonempty (EulerForm N)`).
- `steuerwald`: if `n` is an odd perfect number and `EulerForm n` is given, then it is not the case that
  every prime `q ∣ m` has `n.factorization q = 2`. (`EulerForm n` is an explicit hypothesis of this theorem.)
- `Opn.steuerwald_1937`: **Steuerwald (1937).** No odd perfect number has the form `p^α ∏ q²` with `p`
  prime, `p ≡ α ≡ 1 (mod 4)` and `q` ranging over a finite set of distinct odd primes different from `p`.
- `Opn.exists_prime_pow_four_dvd_of_odd_perfect`: every odd perfect number is divisible by `q⁴` for some odd
  prime `q`.
- Helpers, also proved: `no_prime_pow_perfect` (no prime power `p^α` with `p ≥ 3` is perfect),
  `Opn.three_dvd_phi3` (`q % 3 = 1 → 3 ∣ 1 + q + q²`), the finite-chain lemmas and
  `Opn.steuerwald_three_in_qs_contradiction`.

The elementary Steuerwald argument is due to F. Petrov (MathOverflow question 441971): `(p+1)/2 ∣ n` forces
`3 ∣ n`, then `13 ∣ n`, and the chains through 7, 19, 127 / 13, 31, 331 / 7, 13, 61 / 13, 61, 97 give three
distinct primes `q ∣ n` with `3 ∣ q² + q + 1`, so `27 ∣ n`, contradicting `v₃(n) = 2`.

## What is open (and not claimed)

**The existence of an odd perfect number is open.** Nothing here proves or refutes it, and no theorem here
assumes it. Every result above is a necessary condition on a hypothetical odd perfect number. No bound on an
odd perfect number is proved here (Ochem and Rao, 2012, `> 10^1500`, is cited only).

## Truth Gate

`Opn/Semantics.lean` restates each of the five theorems above in Mathlib vocabulary only (`paper_claim_<id>`),
proves `formal_claim_<id> ↔ paper_claim_<id>`, and pins the paper's sha256 and verbatim quotes in
`truth-gate.lock.json`. See [TRUTH_GATE.md](TRUTH_GATE.md). **All five transcriptions are APPROVED** by Benjamin Stanley Frohman ("Ok approved then. Thanks.", 2026-12-09 23:30 CT; "100% agree", 2026-12-09 23:31 CT).
The `Paper PDF` workflow builds `docs/opn_formalization_preprint.tex` with Tectonic (pinned to the lock).

## CI

- `Lean CI`: layout, headers, `lake build` of every library, `#print axioms` of every theorem
  (`AxiomsCheck.lean` and a generated audit of every theorem), sorry/admit/native_decide/axiom scan.
- `Kernel certificate`: rebuild, coverage, axiom audit, and a replay of every module through the external
  kernel checker.
- `Truth Gate` and `Paper PDF`: as above.

## Related context (not formalized here)

The equal-exponent exclusion for `3 ≤ r ≤ 83` is machine-verified in the independent library at
github.com/mathdiscoveries/odd-perfect-equal-exponents.

## Build

```
lake build
```
