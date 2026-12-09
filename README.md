# Odd Perfect Numbers: Euler Form, Steuerwald, and Cyclotomic Lemmas

[![Lake manifest](https://github.com/BenFrohman/./actions/workflows/lake-manifest.yml/badge.svg?branch=main)](https://github.com/BenFrohman/./actions/workflows/lake-manifest.yml) [![Layout and headers](https://github.com/BenFrohman/./actions/workflows/layout.yml/badge.svg?branch=main)](https://github.com/BenFrohman/./actions/workflows/layout.yml) [![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-blue.svg)](LICENSE) [![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-brightgreen.svg)](https://orcid.org/0009-0006-7068-3718)

Author: [Benjamin Stanley Frohman](https://orcid.org/0009-0006-7068-3718) (ORCID 0009-0006-7068-3718). Licensed under [Apache-2.0](LICENSE); see [NOTICE](NOTICE) and [CITATION.cff](CITATION.cff).


Lean 4 + Mathlib formalization of classical necessary conditions on odd perfect numbers.

## Contents
- `IsOddPerfect` and `EulerForm`
- Cyclotomic divisibility lemma: primes dividing `eval q (cyclotomic r ℤ)` are `r` or `≡ 1 (mod r)`
- Steuerwald 1937: no odd perfect number with all ordinary exponents exactly 2

## Status
Existence of an odd perfect number remains open. These are necessary conditions only.

`Opn/Basic.lean` contains no `sorry`: `prime_dvd_cyclotomic` and `steuerwald` are proved from Mathlib.
The Steuerwald proof is the elementary argument of F. Petrov (MathOverflow question 441971):
`(p+1)/2 ∣ n` forces `3 ∣ n`, then `13 ∣ n`, and the chains through 7, 19, 127 / 13, 31, 331 /
7, 13, 61 / 13, 61, 97 give three distinct primes `q ∣ n` with `3 ∣ q² + q + 1`, so `27 ∣ n`,
contradicting `v₃(n) = 2`. The Lean CI workflow builds the library, prints the axioms of every
theorem (`AxiomsCheck.lean` and the audit step) and rejects anything beyond
`propext`, `Classical.choice`, `Quot.sound`.

No Truth Gate lock (`Semantics.lean` / `paper_claim`) exists in this repository yet.

The equal-exponent exclusion for `3 ≤ r ≤ 83` is already machine-verified in the independent library at mathdiscoveries.org / github.com/mathdiscoveries/odd-perfect-equal-exponents.

## Build
```
lake build
```

## Axioms
All theorems depend only on standard Lean axioms.
