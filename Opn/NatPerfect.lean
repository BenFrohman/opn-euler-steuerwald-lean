/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Opn.Euler

/-!
# Opn.NatPerfect

Bridge between this repository's `IsOddPerfect` (`Opn/Basic.lean`) and Mathlib's `Nat.Perfect`,
and `Nat.Perfect`-phrased versions of the theorems about odd perfect numbers.

* `Opn.isOddPerfect_iff_nat_perfect`: `IsOddPerfect n ↔ Odd n ∧ n.Perfect`.
* `Opn.euler_form_of_odd_and_perfect`: Euler's theorem, for `N` odd with `N.Perfect`.
* `Opn.steuerwald_of_odd_and_perfect`: `steuerwald`, for `n` odd with `n.Perfect`.
* `Opn.steuerwald_1937_of_odd_and_perfect`: Steuerwald (1937), for `N` odd with `N.Perfect`.
* `Opn.exists_prime_pow_four_dvd_of_odd_and_perfect`: the `q ^ 4` corollary, for `N` odd with
  `N.Perfect`.
* `Opn.exists_ordinary_exponent_ge_two_of_odd_and_perfect`: the ordinary-exponent corollary,
  for `n` odd with `n.Perfect`.

These are additive corollaries: no existing theorem, and nothing in the semantics lock
(`Opn/Semantics.lean`, `truth-gate.lock.json`), is changed. The existence of an odd perfect
number is open; it is neither assumed nor claimed here.
-/

namespace Opn

/-- Bridge lemma: the repository's `IsOddPerfect n` (`Odd n ∧ 0 < n ∧ σ 1 n = 2 * n`) is
equivalent to `n` being odd and perfect in Mathlib's sense (`Nat.Perfect`). -/
theorem isOddPerfect_iff_nat_perfect (n : ℕ) : IsOddPerfect n ↔ Odd n ∧ n.Perfect := by
  constructor
  · rintro ⟨hodd, hpos, hσ⟩
    refine ⟨hodd, (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mpr ?_⟩
    rwa [← ArithmeticFunction.sigma_one_apply]
  · rintro ⟨hodd, hperf⟩
    have hpos : 0 < n := hperf.2
    refine ⟨hodd, hpos, ?_⟩
    rw [ArithmeticFunction.sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf

/-- **Euler's theorem**, phrased with Mathlib's `Nat.Perfect`: every odd perfect number `N`
is `p ^ α * m ^ 2` with `p` prime, `p ≡ α ≡ 1 (mod 4)` and `gcd(p, m) = 1`. -/
theorem euler_form_of_odd_and_perfect {N : ℕ} (hodd : Odd N) (hperf : N.Perfect) :
    Nonempty (EulerForm N) :=
  euler_form_of_odd_perfect ((isOddPerfect_iff_nat_perfect N).mpr ⟨hodd, hperf⟩)

/-- `steuerwald`, phrased with Mathlib's `Nat.Perfect`: if `n` is odd and perfect and
`EulerForm n` is given, then it is not the case that every prime `q ∣ m` has
`n.factorization q = 2`. -/
theorem steuerwald_of_odd_and_perfect {n : ℕ} (hodd : Odd n) (hperf : n.Perfect)
    (ef : EulerForm n) (heq : ∀ q ∈ ef.m.primeFactors, n.factorization q = 2) :
    False :=
  _root_.steuerwald ((isOddPerfect_iff_nat_perfect n).mpr ⟨hodd, hperf⟩) ef heq

/-- **Steuerwald's Theorem (1937)**, phrased with Mathlib's `Nat.Perfect`: no odd perfect
number `N` has a `SteuerwaldForm`, i.e. the form `p ^ α * ∏ q ^ 2` with every ordinary
prime to the exponent exactly `2`. -/
theorem steuerwald_1937_of_odd_and_perfect {N : ℕ} (hodd : Odd N) (hperf : N.Perfect)
    (hform : SteuerwaldForm N) :
    False :=
  steuerwald_1937 ((isOddPerfect_iff_nat_perfect N).mpr ⟨hodd, hperf⟩) hform

/-- Corollary, phrased with Mathlib's `Nat.Perfect`: every odd perfect number `N` is
divisible by `q ^ 4` for some odd prime `q`. -/
theorem exists_prime_pow_four_dvd_of_odd_and_perfect {N : ℕ} (hodd : Odd N) (hperf : N.Perfect) :
    ∃ q : ℕ, Nat.Prime q ∧ Odd q ∧ q ^ 4 ∣ N :=
  exists_prime_pow_four_dvd_of_odd_perfect ((isOddPerfect_iff_nat_perfect N).mpr ⟨hodd, hperf⟩)

/-- Corollary of Steuerwald's theorem, phrased with Mathlib's `Nat.Perfect`: any odd perfect
number `n` in Euler form `n = p ^ α * m ^ 2` has an ordinary prime `q ∣ m` with
`2 ≤ m.factorization q`. -/
theorem exists_ordinary_exponent_ge_two_of_odd_and_perfect {n : ℕ} (hodd : Odd n)
    (hperf : n.Perfect) (ef : EulerForm n) :
    ∃ q ∈ ef.m.primeFactors, 2 ≤ ef.m.factorization q :=
  exists_ordinary_exponent_ge_two_of_odd_perfect
    ((isOddPerfect_iff_nat_perfect n).mpr ⟨hodd, hperf⟩) ef

end Opn
