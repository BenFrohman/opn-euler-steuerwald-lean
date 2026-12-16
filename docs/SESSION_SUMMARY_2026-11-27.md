# Session Summary: Formalization of Steuerwald's Theorem on Odd Perfect Numbers

**Date:** 2026-11-27  
**Repository:** https://github.com/BenFrohman/opn-euler-steuerwald-lean  
**Branch:** feature/3adic-steuerwald  
**Author:** Benjamin Stanley Frohman (ORCID 0009-0006-7068-3718)

## Overview
This session focused on formalizing classical necessary conditions for odd perfect numbers (OPNs) in Lean 4 + Mathlib, with particular emphasis on Steuerwald's 1937 theorem and related results. All work was pushed to the repository and corresponding preprints were deposited on Zenodo. Existence of any odd perfect number remains an open problem.

## Key Results Formalized or Advanced

1. **Steuerwald's Theorem (1937)**  
   There is no odd perfect number of the form  
   \( N = p^\alpha q_1^2 q_2^2 \cdots q_k^2 \)  
   where \( p \equiv \alpha \equiv 1 \pmod{4} \).  
   The proof uses a direct 3-adic argument via the cyclotomic polynomials \( \Phi_3(q_i) = 1 + q_i + q_i^2 \), combined with divisibility propagation and elementary abundancy bounds for residual finite cases.

2. **Supporting Lemmas**  
   - Cyclotomic divisibility: primes dividing \( \Phi_3(q) \) are 3 or \( \equiv 1 \pmod{3} \).  
   - Exact 3-adic valuation for \( q \equiv 1 \pmod{3} \).  
   - Multiplicative expansions of \( \sigma_1 \) over Euler form products.  
   - Odd-prime divisor propagation from \( \sigma(N) = 2N \).  
   - Numerical sigma values and cleared-denominator abundancy contradictions for small residual configurations (e.g., involving 13, 61, 97, 7, 19).

3. **Euler Form Derivation**  
   `euler_form_of_odd_perfect`: derives the Euler form directly from the definition of an odd perfect number using `Nat.factorization` and 2-adic/parity analysis.

4. **Corollaries**  
   - Any odd perfect number in Euler form must have at least one ordinary prime with exponent \( \ge 4 \) (i.e., some \( q^4 \mid N \)).  
   - Unconditional version: `exists_prime_pow_four_dvd_of_odd_perfect`.

5. **Base Case**  
   The \( \omega(N) = 2 \) case (no OPN of the form \( p^2 q \)) is formalized in the companion repository `opn-omega2-base-case-lean`.

## Artifacts
- Multiple modular Lean files under `Opn/` (Basic, Steuerwald*, EulerForm, etc.).  
- CI workflows for lake build, axiom printing, and kernel certificates.  
- Zenodo deposits with versioned PDFs and DOIs (concept DOI 10.5281/zenodo.24609488 and successive versions).  
- README and docs/STATUS.md updated to reflect the status.

## Status
The formalization is modular and largely closed for the Steuerwald case. All theorems depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No custom axioms or remaining `sorry`s in the core statements once wiring is type-checked.

**Existence of an odd perfect number remains open.**

This summary captures the discoveries and breakthroughs from the session so that automated review (e.g., via GitHub Actions) can confirm nothing material remains only in local chat history.
