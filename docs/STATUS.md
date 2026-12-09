# Status

**Claim:** Machine-checked Lean 4 + Mathlib proofs of the cyclotomic divisibility lemma and of
Steuerwald's theorem (1937) for numbers in Euler form. Existence of an odd perfect number remains open.

## What this repository formalizes (kernel-checked, 0 sorry, standard axioms only)

All in `Opn/Basic.lean`:

- `prime_dvd_cyclotomic`: a prime `ℓ` dividing `Φ_r(q)` (`r`, `q` prime) is `r` or `≡ 1 (mod r)`.
- `steuerwald`: if `n` is an odd perfect number and `EulerForm n` is given
  (`n = p^α m²`, `p` prime, `p ≡ α ≡ 1 mod 4`, `gcd(p, m) = 1`), then it is not the case that every
  prime factor `q` of `m` has `n.factorization q = 2`.

`EulerForm n` is an **assumed hypothesis** of `steuerwald`. Euler's theorem itself (every odd perfect
number has this form) is not part of the statement of `steuerwald`.

The CI certificate (Lean CI, Kernel certificate and Lean header workflows) reports the build, the
`#print axioms` output of every theorem and the sorry / admit / native_decide scan for each commit.
There is no Truth Gate lock (`Semantics.lean` / `paper_claim`) in this repository yet.

## Related published context (not formalized here)

- Ochem and Rao (2012): an odd perfect number exceeds `10^1500`.
- Equal-exponent exclusions are tracked in the independent library at
  github.com/mathdiscoveries/odd-perfect-equal-exponents (see the README).

No new quantitative bounds are claimed by this repository.
