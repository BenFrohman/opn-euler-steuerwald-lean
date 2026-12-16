# Odd perfect numbers in Lean 4: Euler's form and Steuerwald's theorem

A Lean 4 + Mathlib formalization of two classical necessary conditions on odd perfect numbers. This is formalization work: it checks known theorems in the Lean kernel. It does not prove anything new about odd perfect numbers, and the existence of an odd perfect number remains open.

- Repository: https://github.com/BenFrohman/opn-euler-steuerwald-lean
- Pull request: [#14](https://github.com/BenFrohman/opn-euler-steuerwald-lean/pull/14) (branch `bridge/nat-perfect`, based on main `e890d49`)
- Checked commit: [`2960ebab2e34b30d2a1610a030df3884b5e7f68a`](https://github.com/BenFrohman/opn-euler-steuerwald-lean/commit/2960ebab2e34b30d2a1610a030df3884b5e7f68a) (previous green PR #14 head; CI checked the PR merge commit `25b74732343d23138aa84c89a876b18be8d1f847`, 2026-12-16, CT). The later PR #14 commit adds the reserved new-version DOI 10.5281/zenodo.25296104 to the paper and updates this README; it is checked by its own CI runs and by the merge commit on main.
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

`Opn/Semantics.lean` restates each of the five main theorems above in Mathlib vocabulary only (`paper_claim_<id>`, with a verbatim quote from the paper and the paper's sha256 `a04301fb4b06414031b46752c0444233365d194168196c7b8e8ad784f4462096`), and proves `formal_claim_<id> ↔ paper_claim_<id>` in both directions (not by `Iff.rfl`). The lock is pinned in `truth-gate.lock.json` and checked by the [Truth Gate run](https://github.com/BenFrohman/opn-euler-steuerwald-lean/actions/runs/49821278789) on PR #14, which passed. In PR #14 the paper's sentence "Every restatement was approved by the author on 2026-12-09" was removed, a visible date (December 16, 2026, CT) was added, and the lock was re-pinned to the new paper sha256 `e075a260251264f0575c34e977ae943a5ff7fd0beaa7c00e3d6880eca84a498f`, with no locked statement changed. The DOI placeholder was then replaced by the reserved new-version DOI 10.5281/zenodo.25296104, and the lock was re-pinned to the paper sha256 `a04301fb4b06414031b46752c0444233365d194168196c7b8e8ad784f4462096`, again with no locked statement changed (APPROVED UNDER STANDING RULE OF 2026-12-15). See [TRUTH_GATE.md](TRUTH_GATE.md).

## Rebuild

```
git clone https://github.com/BenFrohman/opn-euler-steuerwald-lean.git && cd opn-euler-steuerwald-lean && git checkout 2960ebab2e34b30d2a1610a030df3884b5e7f68a && lake exe cache get && lake build && lake env lean AxiomsCheck.lean
```

(Requires `elan`; the toolchain is read from `lean-toolchain`.)

## Licence and citation

Lean code, scripts and workflows: Apache-2.0. Paper: CC BY 4.0. Any use must retain the NOTICE and credit the author. See [CITATION.cff](CITATION.cff).
