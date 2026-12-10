# Status

**Claim:** Machine-checked Lean 4 + Mathlib proofs of the cyclotomic divisibility lemma, of Euler's theorem on
the form of an odd perfect number, of Steuerwald's theorem (1937), and of a corollary. **Existence of an odd
perfect number remains open**; nothing here proves or refutes it.

## What this repository formalizes (kernel-checked, 0 sorry, standard axioms only)

- `prime_dvd_cyclotomic` (`Opn/Basic.lean`): a prime `ℓ` dividing `Φ_r(q)` (`r`, `q` prime) is `r` or `≡ 1 (mod r)`.
- `Opn.euler_form_of_odd_perfect` (`Opn/Euler.lean`): **Euler's theorem**, proved. Every odd perfect number `N`
  satisfies `Nonempty (EulerForm N)`, i.e. `N = p^α m²` with `p` prime, `p ≡ α ≡ 1 (mod 4)`, `gcd(p, m) = 1`.
  This is a classical result, not a new one.
- `steuerwald` (`Opn/Basic.lean`): if `n` is an odd perfect number and `EulerForm n` is given, then it is not
  the case that every prime `q` dividing `m` has `n.factorization q = 2`. `EulerForm n` is an explicit hypothesis
  of this theorem (it is discharged by `Opn.euler_form_of_odd_perfect`).
- `Opn.steuerwald_1937` (`Opn/SteuerwaldWiring.lean`): **Steuerwald (1937)**, proved. No odd perfect number `N`
  has the form `p^α ∏_{q ∈ qs} q²` with `p` prime, `p ≡ α ≡ 1 (mod 4)`, `p ∉ qs` and `qs` a finite set of odd
  primes (`SteuerwaldForm N`).
- `Opn.exists_prime_pow_four_dvd_of_odd_perfect` (`Opn/Euler.lean`): every odd perfect number is divisible by
  `q⁴` for some odd prime `q` (Steuerwald's corollary), proved from the two theorems above.
- `Opn.exists_ordinary_exponent_ge_two_of_odd_perfect` (`Opn/SteuerwaldWiring.lean`): for an odd perfect number
  in Euler form `n = p^α m²` some prime `q ∣ m` has `q² ∣ m`.

Helpers, all proved: `Opn.steuerwald_three_in_qs_contradiction`, `Opn.three_dvd_phi3`, `Opn.not_three_dvd_phi3_two`,
`Opn.three_pow_card_dvd_prod`, `no_prime_pow_perfect` (no prime power `p^α` with `p ≥ 3` is perfect) and the chain
lemmas `thirteen_dvd_of_three_sq_dvd`, `sixtyone_dvd_of_thirteen_sq_dvd`, `ninetyseven_dvd_of_sixtyone_sq_dvd`.

Exact hypotheses of `Opn.steuerwald_three_in_qs_contradiction`: `N = p ^ α * ∏ q ∈ qs, q ^ 2`, `σ 1 N = 2 * N`, `p`
prime, `p % 4 = 1`, `α % 4 = 1` (`hα_mod`), `p ∉ qs`, every `q ∈ qs` prime and odd (`hqs_odd`), `3 ∈ qs`, and
`(qs.erase 3).card ≤ 2` (`hcard`; the proof does not use it). The conclusion is `False`. `Opn.three_dvd_phi3`
needs `q % 3 = 1`: for `q = 2` the sum is `7`, so the weaker statement is false (`Opn.not_three_dvd_phi3_two`).

## Truth Gate

`Opn/Semantics.lean` and `truth-gate.lock.json` lock five statements (`cyclotomic`, `euler`, `steuerwald`,
`steuerwald1937`, `fourth`), each as an independent Mathlib-vocabulary `paper_claim` with a proved
`formal_claim ↔ paper_claim`. **All five transcriptions are APPROVED** by Benjamin Stanley Frohman ("Ok approved then. Thanks.", 2026-12-09 23:30 CT; "100% agree", 2026-12-09 23:31 CT). See `TRUTH_GATE.md`.
`.github/workflows/paper.yml` builds `docs/opn_formalization_preprint.tex` to PDF, pinned to the lock.

## CI

The `Lean CI`, `Kernel certificate`, `Lean header`, `Layout and headers`, `Truth Gate` and `Paper PDF` workflows
report the build, the `#print axioms` output of every theorem, the kernel replay and the
sorry / admit / native_decide scan for each commit.

## Not claimed

- Existence (or non-existence) of an odd perfect number is open and is not claimed.
- Ochem and Rao (2012): an odd perfect number exceeds `10^1500`. Cited only; not formalized here.
- Equal-exponent exclusions are tracked in the independent library at
  github.com/mathdiscoveries/odd-perfect-equal-exponents; not formalized here.

No new quantitative bounds are claimed by this repository.
