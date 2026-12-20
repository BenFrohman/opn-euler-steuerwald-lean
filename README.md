# Odd perfect numbers in Lean 4: Bounded non-existence up to 10⁶, Euler's form, and Steuerwald's theorem

A Lean 4 + Mathlib formalization of classical necessary conditions on odd perfect numbers (Euler's form, Steuerwald's 1937 theorem, and the cyclotomic divisibility lemma) together with a kernel-checked bounded non-existence theorem eliminating all odd perfect numbers up to 1,000,000 (`Opn/BoundedNonExistence.lean`). The bounded result is a finite elimination up to 1,000,000, not a general disproof; the existence of an odd perfect number remains open.

- Repository: https://github.com/BenFrohman/opn-euler-steuerwald-lean
- Release / DOI: Version 1.0.3 — [10.5281/zenodo.25456443](https://doi.org/10.5281/zenodo.25456443) (concept DOI [10.5281/zenodo.24611531](https://doi.org/10.5281/zenodo.24611531))
- Toolchain: `leanprover/lean4:v4.30.0`, Mathlib tag `v4.30.0`
- Code licence: Apache-2.0 (see [LICENSE](LICENSE) and [NOTICE](NOTICE)). The paper in `docs/` is CC BY 4.0.
- Author: Benjamin Stanley Frohman, Independent Researcher, Texas, United States (ORCID 0009-0006-7068-3718)
- AI assistance: Much of the Lean code was drafted with my AI collaborator, Mr. Pumpkin Head (AI coding agents working under my direction). I chose the results, reviewed the statements against the paper, and the official CI kernel check below is what certifies them.

## What Lean proves (verbatim)

Definitions (`Opn/Basic.lean`, `Opn/SteuerwaldWiring.lean`). Declarations in `namespace Opn` are shown with the `Opn.` prefix; `IsOddPerfect`, `EulerForm`, `prime_dvd_cyclotomic` and `steuerwald` are in the root namespace. Otherwise the text is verbatim:

```lean
def IsOddPerfect (n : ℕ) : Prop :=
  Odd n ∧ 0 < n ∧ σ 1 n = 2 * n

structure EulerForm (n : ℕ) where
  (p α m : ℕ)
  hp : Nat.Prime p
  hp_mod : p % 4 = 1
  hα_mod : α % 4 = 1
  hcoprime : Nat.Coprime p m
  hn_eq : n = p ^ α * m ^ 2

structure Opn.SteuerwaldForm (N : ℕ) where
  (p α : ℕ)
  (qs : Finset ℕ)
  hp : Nat.Prime p
  hp_mod : p % 4 = 1
  hα_mod : α % 4 = 1
  hp_not_mem : p ∉ qs
  hqs_prime : ∀ q ∈ qs, Nat.Prime q
  hqs_odd : ∀ q ∈ qs, Odd q
  hN : N = p ^ α * ∏ q ∈ qs, q ^ 2
```

Theorems:

```lean
-- Opn/Basic.lean
theorem prime_dvd_cyclotomic {r q ℓ : ℕ} (hr : Nat.Prime r) (hq : Nat.Prime q)
    (hℓ : Nat.Prime ℓ) (h : (ℓ : ℤ) ∣ eval (q : ℤ) (cyclotomic r ℤ)) :
    ℓ = r ∨ ℓ % r = 1

-- Opn/Euler.lean  (Euler's theorem)
theorem Opn.euler_form_of_odd_perfect {N : ℕ} (hperf : IsOddPerfect N) :
    Nonempty (EulerForm N)

-- Opn/Basic.lean  (Euler form is an explicit hypothesis)
theorem steuerwald {n : ℕ} (hn : IsOddPerfect n) (ef : EulerForm n)
    (heq : ∀ q ∈ ef.m.primeFactors, n.factorization q = 2) :
    False

-- Opn/SteuerwaldWiring.lean  (Steuerwald 1937)
theorem Opn.steuerwald_1937 {N : ℕ} (hperf : IsOddPerfect N) (hform : Opn.SteuerwaldForm N) :
    False

-- Opn/Euler.lean  (corollary)
theorem Opn.exists_prime_pow_four_dvd_of_odd_perfect {N : ℕ} (hperf : IsOddPerfect N) :
    ∃ q : ℕ, Nat.Prime q ∧ Odd q ∧ q ^ 4 ∣ N
```

In words:

- `Opn.euler_form_of_odd_perfect`: every odd perfect number is `p^α m²` with `p` prime, `p ≡ α ≡ 1 (mod 4)` and `gcd(p, m) = 1`. Unconditional.
- `Opn.steuerwald_1937`: no odd perfect number has the form `p^α q₁² ⋯ q_k²` with `p` prime, `p ≡ α ≡ 1 (mod 4)` and `q₁, …, q_k` distinct odd primes different from `p`. Unconditional.
- `steuerwald`: for an odd perfect number in Euler form, it is not the case that every prime `q ∣ m` divides `n` to the exact power 2. The Euler form is an explicit hypothesis of this theorem.
- `Opn.exists_prime_pow_four_dvd_of_odd_perfect`: every odd perfect number is divisible by `q⁴` for some odd prime `q`.
- `prime_dvd_cyclotomic`: a prime `ℓ` dividing `Φ_r(q)` (`r`, `q` prime) is `r` or `≡ 1 (mod r)`.

The elementary Steuerwald argument follows F. Petrov (MathOverflow question 441971).

## `Nat.Perfect` versions

`IsOddPerfect` is this repository's own definition. `Opn/NatPerfect.lean` (new in PR #14, imported by the root module `Opn.lean`) connects it to Mathlib's `Nat.Perfect` and restates every theorem above that assumes an odd perfect number with `Odd n` and `n.Perfect` instead. The existing theorems are unchanged. Statements verbatim, namespace `Opn` written out:

```lean
theorem Opn.isOddPerfect_iff_nat_perfect (n : ℕ) : IsOddPerfect n ↔ Odd n ∧ n.Perfect

theorem Opn.euler_form_of_odd_and_perfect {N : ℕ} (hodd : Odd N) (hperf : N.Perfect) :
    Nonempty (EulerForm N)

theorem Opn.steuerwald_of_odd_and_perfect {n : ℕ} (hodd : Odd n) (hperf : n.Perfect)
    (ef : EulerForm n) (heq : ∀ q ∈ ef.m.primeFactors, n.factorization q = 2) :
    False

theorem Opn.steuerwald_1937_of_odd_and_perfect {N : ℕ} (hodd : Odd N) (hperf : N.Perfect)
    (hform : Opn.SteuerwaldForm N) :
    False

theorem Opn.exists_prime_pow_four_dvd_of_odd_and_perfect {N : ℕ} (hodd : Odd N) (hperf : N.Perfect) :
    ∃ q : ℕ, Nat.Prime q ∧ Odd q ∧ q ^ 4 ∣ N

theorem Opn.exists_ordinary_exponent_ge_two_of_odd_and_perfect {n : ℕ} (hodd : Odd n)
    (hperf : n.Perfect) (ef : EulerForm n) :
    ∃ q ∈ ef.m.primeFactors, 2 ≤ ef.m.factorization q
```

The bridge lemma `Opn.isOddPerfect_iff_nat_perfect` is proved with Mathlib's `Nat.perfect_iff_sum_divisors_eq_two_mul` (`h : 0 < n`) and `ArithmeticFunction.sigma_one_apply`. `prime_dvd_cyclotomic` does not mention odd perfect numbers, so it needs no `Nat.Perfect` version.

## Bounded non-existence up to 1,000,000 (`Opn/BoundedNonExistence.lean`)

Combining Euler's form, Steuerwald's theorem (1937), and the divisor-sum constraint `(p + 1) / 2 ∣ m ^ 2`, a pure Lean kernel reduction (`decide`, zero `native_decide`, standard axioms only) rules out all candidates with `n ≤ 1_000_000`:

```lean
theorem Opn.no_odd_perfect_le_1000000 : ∀ n ≤ 1000000, ¬ (Odd n ∧ n.Perfect)

theorem Opn.not_isOddPerfect_le_1000000 : ∀ n ≤ 1000000, ¬ IsOddPerfect n
```

Supporting lemmas in `Opn/BoundedNonExistence.lean`: `Opn.sigma_euler_form_eq`, `Opn.half_succ_prime_dvd_sq`, `Opn.sumDivisorsSq_eq`, and `Opn.checkAllM_1000000` (depends on no axioms).

## What is not claimed

- Nothing here proves or refutes the existence of an odd perfect number, and no theorem assumes one exists. Each result is a necessary condition on a hypothetical odd perfect number.
- The results are not new mathematics. Euler's theorem is Euler (18th century, published posthumously) and Steuerwald's theorem is from 1937.
- They are not the first Lean formalization of Euler's form: [umpolungfish/odd-perfect-numbers](https://github.com/umpolungfish/odd-perfect-numbers) states and, per its README, proves it (I did not build that repository). I did not find Euler's form or Steuerwald's theorem in Mathlib: I looked at Mathlib master (cbec901b) and at the pinned revision c5ea0035, and neither has them, nor a `proof_wanted` for them. Only the even case is there, in `Archive/Wiedijk100Theorems/PerfectNumbers.lean` (`Theorems100.Nat.eq_two_pow_mul_prime_mersenne_of_even_perfect`). I did not search open Mathlib pull requests or Zulip.
- `IsOddPerfect` is defined in this repository as `Odd n ∧ 0 < n ∧ σ 1 n = 2 * n`. The main statements use `IsOddPerfect` rather than Mathlib's `Nat.Perfect`. The Semantics lock below restates each of the five headline theorems in plain Mathlib vocabulary (divisor sums) and proves the two forms equivalent. PR #14 adds the bridge `Opn.isOddPerfect_iff_nat_perfect` to `Nat.Perfect` and `Nat.Perfect`-phrased versions of the theorems (see above).
- The early git history (2026-11-27 to 2026-12-05) contained `sorry`. Commit `78d91e1` is titled "Complete end-to-end sorry-free Steuerwald theorem" but still contained one `sorry`; PR #9 removed it on 2026-12-05. The checked commit above has none.

## Kernel check (from the official CI run on PR #14, not from a local build)

`lake build` succeeds on the PR #14 merge commit `25b7473` (head `2960eba`): "Build completed successfully (8487 jobs)." ([Lean CI run](https://github.com/BenFrohman/opn-euler-steuerwald-lean/actions/runs/49821278391), [Kernel certificate run](https://github.com/BenFrohman/opn-euler-steuerwald-lean/actions/runs/49821279062)). The `.lean` files contain 0 occurrences of `sorry`, `admit`, `native_decide`, `ofReduceBool` or `sorryAx`, and no `axiom` declarations (CI scan over 15 tracked files). All 12 repository modules are replayed through Lean's kernel checker (leanchecker, one module per run): 12 of 12, 0 failures. Mathlib itself is not replayed, and the checker is a documented patched LeanChecker (CI changes its prefix match to an exact module match).

The Kernel certificate audit printed, for the six new theorems:

```
'Opn.isOddPerfect_iff_nat_perfect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opn.euler_form_of_odd_and_perfect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opn.steuerwald_of_odd_and_perfect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opn.steuerwald_1937_of_odd_and_perfect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opn.exists_prime_pow_four_dvd_of_odd_and_perfect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opn.exists_ordinary_exponent_ge_two_of_odd_and_perfect' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`lake env lean AxiomsCheck.lean` printed (Lean CI run 49821278391):

```
'prime_dvd_cyclotomic' depends on axioms: [propext, Classical.choice, Quot.sound]
'steuerwald' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opn.euler_form_of_odd_perfect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opn.exists_prime_pow_four_dvd_of_odd_perfect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opn.steuerwald_1937' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opn.exists_ordinary_exponent_ge_two_of_odd_perfect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opn.steuerwald_three_in_qs_contradiction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Opn.three_dvd_phi3' depends on axioms: [propext, Quot.sound]
'Opn.not_three_dvd_phi3_two' depends on axioms: [propext]
'Opn.three_pow_card_dvd_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
'no_prime_pow_perfect' depends on axioms: [propext, Classical.choice, Quot.sound]
'thirteen_dvd_of_three_sq_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'sixtyone_dvd_of_thirteen_sq_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ninetyseven_dvd_of_sixtyone_sq_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Two helper lemmas (`Opn.three_dvd_phi3`, `Opn.not_three_dvd_phi3_two`) print a strict subset of the three standard axioms. The audit covers all 135 theorem constants (including compiler-generated auxiliary ones) in the 12 built modules, and every one depends only on propext, Classical.choice, Quot.sound (Lean CI: "theorems audited: 135"). The independent audit lists the 88 non-internal theorem declarations and also passes (Kernel certificate: "AUDIT PASS: 88 theorems in 11 modules"; the root module `Opn` has no theorems, hence 11 modules).

CI also reports compiler warnings (deprecated `push_neg`, unused variables); there are no errors.

## Semantics lock ("Truth Gate")

`Opn/Semantics.lean` restates each of the seven headline results (five classical theorems/corollaries plus `Opn.no_odd_perfect_le_1000000` and `Opn.not_isOddPerfect_le_1000000`) in Mathlib vocabulary only (`paper_claim_<id>`, with verbatim quotes from `docs/opn_formalization_preprint.tex` and paper sha256 `a905503021487ba61930fe74c2786979f93488be41dcf4e4f75baed0d0e363ac`), and proves `formal_claim_<id> ↔ paper_claim_<id>` in both directions (never by `Iff.rfl`). The lock is pinned in `truth-gate.lock.json` and checked by the Truth Gate workflow on every push and pull request to `main`. See [TRUTH_GATE.md](TRUTH_GATE.md).

## Rebuild

```
git clone https://github.com/BenFrohman/opn-euler-steuerwald-lean.git && cd opn-euler-steuerwald-lean && lake exe cache get && lake build && lake env lean AxiomsCheck.lean
```

(Requires `elan`; the toolchain is read from `lean-toolchain`.)

## Licence

Lean code, scripts and workflows: Apache-2.0 (see [LICENSE](LICENSE) and [NOTICE](NOTICE)). Paper (`docs/opn_formalization_preprint.tex`): CC BY 4.0 (see [LICENSE-paper](LICENSE-paper)). See also [SECURITY.md](SECURITY.md) and [AUTHORS.md](AUTHORS.md).

## Citation

If you use this formalization or paper, please cite it via [CITATION.cff](CITATION.cff) or the Zenodo record:

- **Zenodo DOI (v1.0.3):** [https://doi.org/10.5281/zenodo.25456443](https://doi.org/10.5281/zenodo.25456443)
- **Concept DOI (all versions):** [https://doi.org/10.5281/zenodo.24611531](https://doi.org/10.5281/zenodo.24611531)

```bibtex
@software{frohman2026opn,
  author       = {Frohman, Benjamin Stanley},
  title        = {Odd Perfect Numbers in Lean 4: Bounded Non-Existence up to 10^6, Euler's Form, Steuerwald's Theorem, and Cyclotomic Divisibility},
  year         = {2026},
  version      = {1.0.3},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25456443},
  url          = {https://doi.org/10.5281/zenodo.25456443}
}
```
