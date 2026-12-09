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

Euler's theorem is proved separately, in `Opn/Euler.lean` (a classical result, not an open problem):

- `Opn.euler_form_of_odd_perfect`: every odd perfect number `N` satisfies `Nonempty (EulerForm N)`.
- `Opn.exists_prime_pow_four_dvd_of_odd_perfect`: some prime `q` has `q^4 ∣ N` (Steuerwald's corollary).

The remaining `Opn/Steuerwald*.lean` modules wire `steuerwald` to `Opn.euler_form_of_odd_perfect`
(`Opn.steuerwald_1937`, `Opn.exists_ordinary_exponent_ge_two_of_odd_perfect`,
`Opn.steuerwald_three_in_qs_contradiction`) and hold small `σ(q²)` helper lemmas. All of them are
kernel-checked with 0 sorry and are covered by `AxiomsCheck.lean`.

Exact hypotheses of `Opn.steuerwald_three_in_qs_contradiction` (as the kernel has them): `N = p ^ α * ∏ q ∈ qs, q ^ 2`,
`σ 1 N = 2 * N`, `p` prime, `p % 4 = 1`, `α % 4 = 1` (`hα_mod`), `p ∉ qs`, every `q ∈ qs` prime and odd
(`hqs_odd`), `3 ∈ qs`, and `(qs.erase 3).card ≤ 2` (`hcard`; the proof does not use it). The conclusion is `False`.
The conditions `hα_mod` and `hqs_odd` are the Euler-form conditions of `SteuerwaldForm`; they are not optional.

`Opn/Steuerwald3Adic.lean` states the mod-3 fact in its true form: `Opn.three_dvd_phi3 : q % 3 = 1 → 3 ∣ 1 + q + q ^ 2`.
The hypothesis `q % 3 = 1` is required: for `q = 2` the sum is `7`, so the weaker statement "`¬ 3 ∣ q → 3 ∣ 1 + q + q ^ 2`"
is false (`Opn.not_three_dvd_phi3_two`). `no_prime_pow_perfect` (no prime power `p ^ α` with `p ≥ 3` is perfect) is proved.

The CI certificate (Lean CI, Kernel certificate and Lean header workflows) reports the build, the
`#print axioms` output of every theorem and the sorry / admit / native_decide scan for each commit.
There is no Truth Gate lock (`Semantics.lean` / `paper_claim`) in this repository yet.

## Related published context (not formalized here)

- Ochem and Rao (2012): an odd perfect number exceeds `10^1500`.
- Equal-exponent exclusions are tracked in the independent library at
  github.com/mathdiscoveries/odd-perfect-equal-exponents (see the README).

No new quantitative bounds are claimed by this repository.
