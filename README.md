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

The equal-exponent exclusion for `3 ≤ r ≤ 83` is already machine-verified in the independent library at mathdiscoveries.org / github.com/mathdiscoveries/odd-perfect-equal-exponents.

## Build
```
lake build
```

## Axioms
All theorems depend only on standard Lean axioms.
