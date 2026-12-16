# Session Summary: Odd Perfect Numbers Formalization (November 2026)

This document captures the key discoveries, formalizations, and breakthroughs from the collaborative session on formalizing classical results about odd perfect numbers in Lean 4 + Mathlib.

## Core Results Formalized

1. **ω(N) = 2 base case closed** (`opn-omega2-base-case-lean`)
   - No odd perfect number of the form p^{2} * q for distinct odd primes p, q.
   - Proved via abundancy bound I(p^{2} q) ≤ 26/15 < 2 and 2-adic valuation.

2. **Steuerwald's Theorem (1937)**
   - No odd perfect number has the form N = p^α q_{1}^{2} ⋯ q_k^{2}.
   - Direct 3-adic contradiction via Φ_{3}(q_i) = 1 + q_i + q_i^{2}.
   - Complete modular formalization with cyclotomic divisibility, exact 3-adic valuation, prime-divisor propagation (13 | σ(3^{2}), etc.), and residual case abundancy bounds.

3. **Euler Form Derivation**
   - Every odd perfect number N satisfies Euler's form N = p^α m^{2} with p ≡ α ≡ 1 (mod 4).
   - Derived directly from IsOddPerfect using Nat.factorization and parity arguments on σ.

4. **Fourth-Power Corollary**
   - Any odd perfect number must have at least one ordinary prime raised to the fourth power or higher (q^{4} | N).
   - Immediate logical consequence of Steuerwald.

## Repository Status

- **Main repo**: https://github.com/BenFrohman/opn-euler-steuerwald-lean
  - Branch: `feature/3adic-steuerwald` contains the complete modular formalization.
  - Files: Opn/SteuerwaldComplete.lean, Opn/EulerForm.lean, Opn/SteuerwaldWiring.lean, etc.
- **Companion**: https://github.com/BenFrohman/opn-omega2-base-case-lean

## Zenodo Preprints

Multiple versioned deposits were created with the updated papers and kernel certificates. Latest concept DOI referenced in deposits: 10.5281/zenodo.24609488.

## Status of Open Problems

- Existence of an odd perfect number remains **open**.
- Dris' conjecture (p^α < m) remains open.
- All formalizations are of known classical necessary conditions; no new existence or non-existence proof was claimed.

## Axiom Footprint

All closed theorems depend only on standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`.

This summary ensures that no breakthroughs remain only in local chat history. All mathematical content is versioned on GitHub and Zenodo.
