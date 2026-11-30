# Odd Perfect Numbers: Euler Form, Steuerwald, and Cyclotomic Lemmas

[![Kernel certificate](https://github.com/BenFrohman/opn-euler-steuerwald-lean/actions/workflows/kernel-certificate.yml/badge.svg?branch=main)](https://github.com/BenFrohman/opn-euler-steuerwald-lean/actions/workflows/kernel-certificate.yml)
[![Lean header](https://github.com/BenFrohman/opn-euler-steuerwald-lean/actions/workflows/lean-header.yml/badge.svg?branch=main)](https://github.com/BenFrohman/opn-euler-steuerwald-lean/actions/workflows/lean-header.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24609488.svg)](https://doi.org/10.5281/zenodo.24609488)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0006--7068--3718-brightgreen.svg)](https://orcid.org/0009-0006-7068-3718)

**Author**: Benjamin Stanley Frohman · **ORCID**: [0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718) · **License**: Apache-2.0

Lean 4 + Mathlib formalization of classical necessary conditions on odd perfect numbers.

## Contents
- `IsOddPerfect` and `EulerForm`
- Cyclotomic divisibility lemma: primes dividing `eval q (cyclotomic r ℤ)` are `r` or `≡ 1 (mod r)`
- Steuerwald 1937: no odd perfect number with all ordinary exponents exactly 2

## Status
Existence of an odd perfect number remains open. These are necessary conditions only.

The equal-exponent exclusion for `3 ≤ r ≤ 83` is already machine-verified in the independent library at mathdiscoveries.org / github.com/mathdiscoveries/odd-perfect-equal-exponents.

## Proof status

`Opn/Basic.lean` still contains `sorry` in `prime_dvd_cyclotomic` and `steuerwald`, so these
statements are **not yet machine-checked**. The Kernel certificate workflow reports the sorry
scan, `#print axioms` and `leanchecker` replay for each commit; its artifact is the only
certificate of record.

## Papers (Zenodo)

- Euler's Form for Odd Perfect Numbers: Machine-Verified Statement, Kernel Certificate, and Reproducibility Notes. [10.5281/zenodo.24609488](https://doi.org/10.5281/zenodo.24609488) (concept DOI)
- Euler's Form for Odd Perfect Numbers: A Machine-Verified Statement and Reproducibility Notes. [10.5281/zenodo.24608883](https://doi.org/10.5281/zenodo.24608883) (concept DOI)

## Build

```bash
# toolchain: lean-toolchain (elan installs it); dependencies pinned by lake-manifest.json
lake exe cache get
lake build
```

## License

Apache License 2.0. Copyright (c) 2026 Benjamin Stanley Frohman. See [LICENSE](LICENSE).
